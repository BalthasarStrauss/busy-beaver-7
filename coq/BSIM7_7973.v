(* BSIM7_7973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48494434107604 ops=35172413 p=12 *)
Lemma bsim_7973_00 : halts (TM_from_str "1RB0LF_0RC1RG_1RD1RC_0RE0RB_1LF---_1LA1LF_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35172429). vm_cast_no_check (eq_refl (Some true)). Qed.
