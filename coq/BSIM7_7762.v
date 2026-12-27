(* BSIM7_7762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103673745112689 ops=30051428 p=12 *)
Lemma bsim_7762_00 : halts (TM_from_str "1RB0RC_0LC0RA_0LF1RD_1LE---_1LB0LE_1RG0LC_0RG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30051444). vm_cast_no_check (eq_refl (Some true)). Qed.
