(* BSIM7_13751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51336967550985 ops=20769105 p=8 *)
Lemma bsim_13751_00 : halts (TM_from_str "1RB1RF_0RC1RA_1LD1RG_1LE0LD_1RA0LC_1RE0LC_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20769121). vm_cast_no_check (eq_refl (Some true)). Qed.
