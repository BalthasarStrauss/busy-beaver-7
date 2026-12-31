(* BSIM7_18399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49650022486691 ops=23156773 p=12 *)
Lemma bsim_18399_00 : halts (TM_from_str "1RB1RD_1RC1RC_1RD1RA_1LE1RF_1RB0LD_0RA0RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23156789). vm_cast_no_check (eq_refl (Some true)). Qed.
