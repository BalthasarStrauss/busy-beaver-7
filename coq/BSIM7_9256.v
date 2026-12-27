(* BSIM7_9256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=189512895851 ops=41524603 p=12 *)
Lemma bsim_9256_00 : halts (TM_from_str "1RB0RC_0LC0RD_1LF1LD_0RE1RA_---0LC_0RG1LB_1LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41524619). vm_cast_no_check (eq_refl (Some true)). Qed.
