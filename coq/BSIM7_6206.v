(* BSIM7_6206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103887966875 ops=37686861 p=12 *)
Lemma bsim_6206_00 : halts (TM_from_str "1RB1LD_1RC0LF_1LA1RE_0LA0LB_1RC1RD_0RF1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37686877). vm_cast_no_check (eq_refl (Some true)). Qed.
