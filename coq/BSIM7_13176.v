(* BSIM7_13176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51942057163 ops=28643340 p=12 *)
Lemma bsim_13176_00 : halts (TM_from_str "1RB---_0RC1RG_1LD0RF_0LE0LD_1LG1RB_1LD1RA_0RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28643356). vm_cast_no_check (eq_refl (Some true)). Qed.
