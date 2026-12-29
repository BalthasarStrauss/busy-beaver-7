(* BSIM7_11876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128682319878443 ops=31355178 p=12 *)
Lemma bsim_11876_00 : halts (TM_from_str "1RB1RF_1RC0LA_0LD0RA_1LB1LE_1LG1LF_0LC---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31355194). vm_cast_no_check (eq_refl (Some true)). Qed.
