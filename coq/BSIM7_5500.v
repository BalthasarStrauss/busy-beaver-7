(* BSIM7_5500.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5500) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43504858354967 ops=35223115 p=8 *)
Lemma bsim_5500_00 : halts (TM_from_str "1RB1RC_1RC0RG_0RD0RB_1LE1RF_0LA0LF_1LE0RG_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35223131). vm_cast_no_check (eq_refl (Some true)). Qed.
