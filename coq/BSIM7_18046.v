(* BSIM7_18046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51336967550990 ops=20769105 p=8 *)
Lemma bsim_18046_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0RA_1LG1LE_1LC0RA_0LE---_0LA1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20769121). vm_cast_no_check (eq_refl (Some true)). Qed.
