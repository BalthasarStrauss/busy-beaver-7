(* BSIM7_7230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16645812536976 ops=22361527 p=12 *)
Lemma bsim_7230_00 : halts (TM_from_str "1RB0RE_1LC1RE_0RB0LD_1LC0LD_1RF1RG_0LF0RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22361543). vm_cast_no_check (eq_refl (Some true)). Qed.
