(* BSIM7_15869.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15869) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33659627797641 ops=22944209 p=12 *)
Lemma bsim_15869_00 : halts (TM_from_str "1RB1RG_0RC1RF_1LD0RD_0LE0LD_1RF1LD_1RA---_1RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22944225). vm_cast_no_check (eq_refl (Some true)). Qed.
