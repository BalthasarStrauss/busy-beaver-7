(* BSIM7_8870.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124116408321874 ops=40857192 p=7 *)
Lemma bsim_8870_00 : halts (TM_from_str "1RB0RC_1LC0RF_0RA0LD_0LE1RG_1RC0LC_0RD0RA_1LC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40857208). vm_cast_no_check (eq_refl (Some true)). Qed.
