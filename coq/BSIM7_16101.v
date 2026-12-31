(* BSIM7_16101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114683369492723 ops=20213136 p=12 *)
Lemma bsim_16101_00 : halts (TM_from_str "1RB1LE_1RC1LC_1LD0RC_1LG0LA_0LF1LC_1LD---_0LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20213152). vm_cast_no_check (eq_refl (Some true)). Qed.
