(* BSIM7_12738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081338230088 ops=35230921 p=12 *)
Lemma bsim_12738_00 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_0RC0RB_0RG---_0LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35230937). vm_cast_no_check (eq_refl (Some true)). Qed.
