(* BSIM7_10704.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10704) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120465510445302 ops=44855853 p=12 *)
Lemma bsim_10704_00 : halts (TM_from_str "1RB0LD_1RC1LE_0RD0LC_0LE1LF_1LC0RE_1RG---_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44855869). vm_cast_no_check (eq_refl (Some true)). Qed.
