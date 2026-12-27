(* BSIM7_7578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=167353675787 ops=24890589 p=12 *)
Lemma bsim_7578_00 : halts (TM_from_str "1RB1RB_1RC0LD_1RD0RF_1LB0RE_1LD---_1RG1RA_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24890605). vm_cast_no_check (eq_refl (Some true)). Qed.
