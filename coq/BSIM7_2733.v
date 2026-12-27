(* BSIM7_2733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5573594899220 ops=27779072 p=12 *)
Lemma bsim_2733_00 : halts (TM_from_str "1RB0RF_0RC1RC_1LD1RF_0LE0LD_1RF1LD_1RA0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27779088). vm_cast_no_check (eq_refl (Some true)). Qed.
