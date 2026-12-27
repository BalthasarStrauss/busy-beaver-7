(* BSIM7_11084.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11084) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41064725672 ops=29974433 p=6 *)
Lemma bsim_11084_00 : halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1RA0RF_1LG1LF_1RD0LA_1LF1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29974449). vm_cast_no_check (eq_refl (Some true)). Qed.
