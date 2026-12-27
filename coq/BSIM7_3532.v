(* BSIM7_3532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120664357009751 ops=28880506 p=12 *)
Lemma bsim_3532_00 : halts (TM_from_str "1RB1RE_0LC0RA_1RF1LD_1LE0LB_0RF1RC_1RA1LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28880522). vm_cast_no_check (eq_refl (Some true)). Qed.
