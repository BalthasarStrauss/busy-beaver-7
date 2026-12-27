(* BSIM7_6399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48794962991 ops=23227628 p=12 *)
Lemma bsim_6399_00 : halts (TM_from_str "1RB0RD_1LC0RE_1RA0LD_1LE0RF_0LC1RG_1LC0LA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
