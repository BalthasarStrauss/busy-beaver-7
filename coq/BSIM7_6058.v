(* BSIM7_6058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49312279531928 ops=37397393 p=12 *)
Lemma bsim_6058_00 : halts (TM_from_str "1RB1LF_0LB0RC_1LD1RC_1LA1RE_0RB0RD_---1LG_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37397409). vm_cast_no_check (eq_refl (Some true)). Qed.
