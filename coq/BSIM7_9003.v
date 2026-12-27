(* BSIM7_9003.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9003) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77778538310347 ops=41348102 p=8 *)
Lemma bsim_9003_00 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1LA1RF_0LA1RC_0RG0RD_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41348118). vm_cast_no_check (eq_refl (Some true)). Qed.
