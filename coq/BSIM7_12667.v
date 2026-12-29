(* BSIM7_12667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85031617692693 ops=26837992 p=12 *)
Lemma bsim_12667_00 : halts (TM_from_str "1RB---_0LC0RF_1RG1LD_0LE0LD_1RF1RA_0RC0LG_1LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26838008). vm_cast_no_check (eq_refl (Some true)). Qed.
