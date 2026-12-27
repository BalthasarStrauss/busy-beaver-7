(* BSIM7_8399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46906578848589 ops=39471658 p=12 *)
Lemma bsim_8399_00 : halts (TM_from_str "1RB0RD_1LC1RD_0LA1LD_1RA0RE_1RF0LF_0LC0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39471674). vm_cast_no_check (eq_refl (Some true)). Qed.
