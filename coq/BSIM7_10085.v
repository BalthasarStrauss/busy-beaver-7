(* BSIM7_10085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58961497048138 ops=23166352 p=12 *)
Lemma bsim_10085_00 : halts (TM_from_str "1RB0LG_0LC0RA_1LG1RD_1RE---_0RF0RE_0RC1RC_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23166368). vm_cast_no_check (eq_refl (Some true)). Qed.
