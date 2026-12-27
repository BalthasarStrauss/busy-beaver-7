(* BSIM7_10706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150702780677255 ops=44871626 p=12 *)
Lemma bsim_10706_00 : halts (TM_from_str "1RB0LD_0LC0LF_0RG1RD_0RE---_1LB0LE_1LE0RC_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44871642). vm_cast_no_check (eq_refl (Some true)). Qed.
