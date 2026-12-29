(* BSIM7_13178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171736956494 ops=29130102 p=9 *)
Lemma bsim_13178_00 : halts (TM_from_str "1RB0RA_0RC1LF_0RD1RF_1RE1RG_0RF---_1LB1RG_0RA0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 29130118). vm_cast_no_check (eq_refl (Some true)). Qed.
