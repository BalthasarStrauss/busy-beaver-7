(* BSIM7_2606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773896639334 ops=29471573 p=12 *)
Lemma bsim_2606_00 : halts (TM_from_str "1RB0LG_0LC0RF_1LA0RD_1LE---_0LC0LD_1RB0RF_1RB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
