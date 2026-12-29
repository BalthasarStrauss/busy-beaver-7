(* BSIM7_1904.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3574317555534 ops=7460338 p=12 *)
Lemma bsim_1904_00 : halts (TM_from_str "1RB0RC_1LA0LF_0RB1RD_1LE1RA_0LC0LE_1RG1RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7460354). vm_cast_no_check (eq_refl (Some true)). Qed.
