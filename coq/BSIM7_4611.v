(* BSIM7_4611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154228754322479 ops=32906834 p=12 *)
Lemma bsim_4611_00 : halts (TM_from_str "1RB0RE_1LC0RC_1LE1LD_1RE0LC_1RA0RF_1RG0LE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32906850). vm_cast_no_check (eq_refl (Some true)). Qed.
