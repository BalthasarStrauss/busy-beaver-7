(* BSIM7_11570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43525725948966 ops=31240397 p=10 *)
Lemma bsim_11570_00 : halts (TM_from_str "1RB0RB_1RC0LE_0LD1RD_0RF1RE_1LB0LE_1RA0RG_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31240413). vm_cast_no_check (eq_refl (Some true)). Qed.
