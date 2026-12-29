(* BSIM7_6086.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6086) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59328946994 ops=89198903 p=4 *)
Lemma bsim_6086_00 : halts (TM_from_str "1RB1LB_1LC---_1LD1RC_0LA0LE_1LG1RF_0RE0RA_0LD0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 89198919). vm_cast_no_check (eq_refl (Some true)). Qed.
