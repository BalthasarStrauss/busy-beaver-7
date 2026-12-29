(* BSIM7_2401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31192197075346 ops=15911485 p=12 *)
Lemma bsim_2401_00 : halts (TM_from_str "1RB---_1RC0LC_1LD1RG_1LF1LE_0LA0RB_1LG1RC_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 15911501). vm_cast_no_check (eq_refl (Some true)). Qed.
