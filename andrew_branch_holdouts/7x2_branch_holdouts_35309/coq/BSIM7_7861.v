(* BSIM7_7861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12970237745024872 ops=575226044 p=12 *)
Lemma bsim_7861_00 : halts (TM_from_str "1RB0LC_1RC1LD_1LD---_1LE1LD_1RF0LD_0RA1RG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 575226060). vm_cast_no_check (eq_refl (Some true)). Qed.
