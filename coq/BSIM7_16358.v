(* BSIM7_16358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17463353566996 ops=20101453 p=12 *)
Lemma bsim_16358_00 : halts (TM_from_str "1RB1RE_0RC---_1RD0RG_1LE1LD_0RF0LD_1RC1RF_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20101469). vm_cast_no_check (eq_refl (Some true)). Qed.
