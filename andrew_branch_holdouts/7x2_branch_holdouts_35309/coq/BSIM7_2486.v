(* BSIM7_2486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11929918356827 ops=17141418 p=12 *)
Lemma bsim_2486_00 : halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LC0LD_0RA0RF_1RE0RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141434). vm_cast_no_check (eq_refl (Some true)). Qed.
