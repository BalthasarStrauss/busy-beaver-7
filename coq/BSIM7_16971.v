(* BSIM7_16971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19013457796922 ops=23476390 p=12 *)
Lemma bsim_16971_00 : halts (TM_from_str "1RB0LD_0RC1LF_1LD---_0LE1LD_1RA0RF_0LG1RF_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23476406). vm_cast_no_check (eq_refl (Some true)). Qed.
