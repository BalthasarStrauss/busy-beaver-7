(* BSIM7_3546.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3546) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42125002657 ops=31002133 p=12 *)
Lemma bsim_3546_00 : halts (TM_from_str "1RB---_1LC0LG_1RA1LD_0LE1RF_0RF1LB_1RD1RE_1LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31002149). vm_cast_no_check (eq_refl (Some true)). Qed.
