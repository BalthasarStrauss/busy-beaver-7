(* BSIM7_4483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38311966435067 ops=32240992 p=12 *)
Lemma bsim_4483_00 : halts (TM_from_str "1RB1RF_0LC1RC_1LG1LD_1LE1LB_1RA---_1RA0RF_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32241008). vm_cast_no_check (eq_refl (Some true)). Qed.
