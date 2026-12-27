(* BSIM7_2556.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49100477429925 ops=23599659 p=12 *)
Lemma bsim_2556_00 : halts (TM_from_str "1RB0RD_0LC1RA_1LF1LD_1RE1LE_0LC0RB_0LG1LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23599675). vm_cast_no_check (eq_refl (Some true)). Qed.
