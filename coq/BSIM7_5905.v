(* BSIM7_5905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82868200751665 ops=37045048 p=7 *)
Lemma bsim_5905_00 : halts (TM_from_str "1RB0RD_0RC1RG_1LD1RF_1LE0LD_1RC1LD_0RA1RF_---0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37045064). vm_cast_no_check (eq_refl (Some true)). Qed.
