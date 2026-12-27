(* BSIM7_11128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176921189273449 ops=37046485 p=12 *)
Lemma bsim_11128_00 : halts (TM_from_str "1RB0LG_0RC0LF_1RD1RF_1LE1RA_---1RC_1LG1RG_0RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37046501). vm_cast_no_check (eq_refl (Some true)). Qed.
