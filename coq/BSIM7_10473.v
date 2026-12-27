(* BSIM7_10473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95815399562468 ops=44678912 p=10 *)
Lemma bsim_10473_00 : halts (TM_from_str "1RB0RA_1RC1RA_0LD0RC_1LG1LE_---1RF_1LB0LG_1LF1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44678928). vm_cast_no_check (eq_refl (Some true)). Qed.
