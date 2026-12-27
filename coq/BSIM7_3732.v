(* BSIM7_3732.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773899769179 ops=29471573 p=12 *)
Lemma bsim_3732_00 : halts (TM_from_str "1RB---_1LC0RA_0LD0RD_1RF1LE_1RC0LE_1LE0RG_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
