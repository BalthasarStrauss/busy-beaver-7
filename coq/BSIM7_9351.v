(* BSIM7_9351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176242023336805 ops=41985246 p=12 *)
Lemma bsim_9351_00 : halts (TM_from_str "1RB0RD_1LC1LB_1RA0LB_0RE1RA_---1RF_1RG1LB_0LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41985262). vm_cast_no_check (eq_refl (Some true)). Qed.
