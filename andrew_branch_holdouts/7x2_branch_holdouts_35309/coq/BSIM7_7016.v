(* BSIM7_7016.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7016) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=220924049921 ops=239023486 p=4 *)
Lemma bsim_7016_00 : halts (TM_from_str "1RB1LD_1LC---_1LD1RC_0LA0LE_1LG1RF_0RE0RA_0LD0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 239023502). vm_cast_no_check (eq_refl (Some true)). Qed.
