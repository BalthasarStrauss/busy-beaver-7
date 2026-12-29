(* BSIM7_6954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180317731707 ops=230370460 p=4 *)
Lemma bsim_6954_00 : halts (TM_from_str "1RB1RG_1RC---_1LD1RC_1LB0LE_1LG1RF_0RE0RA_0LD0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 230370476). vm_cast_no_check (eq_refl (Some true)). Qed.
