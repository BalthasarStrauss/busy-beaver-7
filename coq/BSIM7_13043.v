(* BSIM7_13043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27487864876668 ops=31485225 p=12 *)
Lemma bsim_13043_00 : halts (TM_from_str "1RB---_0LC1LB_1RD0LB_1RE1RA_1LC0RF_1RG1LF_0RE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31485241). vm_cast_no_check (eq_refl (Some true)). Qed.
