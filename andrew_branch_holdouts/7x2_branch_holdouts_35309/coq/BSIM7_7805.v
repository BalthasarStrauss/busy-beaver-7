(* BSIM7_7805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8769600252336347 ops=477105667 p=12 *)
Lemma bsim_7805_00 : halts (TM_from_str "1RB0RF_0RC0RA_1RD0LA_1LE1RB_1LF0LE_1RG0LE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477105683). vm_cast_no_check (eq_refl (Some true)). Qed.
