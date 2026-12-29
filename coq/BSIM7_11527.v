(* BSIM7_11527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891176261573 ops=25216847 p=12 *)
Lemma bsim_11527_00 : halts (TM_from_str "1RB---_1LB0RC_0RE1RD_0LD1LE_0LF1RF_1RA0LG_1LG1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25216863). vm_cast_no_check (eq_refl (Some true)). Qed.
