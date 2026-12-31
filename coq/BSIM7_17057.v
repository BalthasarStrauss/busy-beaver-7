(* BSIM7_17057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32659216024 ops=20909220 p=12 *)
Lemma bsim_17057_00 : halts (TM_from_str "1RB1RD_0LC1RE_1RD1LB_1RA1RD_1LG0RF_1RE1LB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20909236). vm_cast_no_check (eq_refl (Some true)). Qed.
