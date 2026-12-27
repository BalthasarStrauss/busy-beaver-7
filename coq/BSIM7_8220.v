(* BSIM7_8220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22346497545483 ops=38418731 p=12 *)
Lemma bsim_8220_00 : halts (TM_from_str "1RB1LB_1RC1LD_1RD1RF_1LB1LE_1LD0LA_0RC1RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38418747). vm_cast_no_check (eq_refl (Some true)). Qed.
