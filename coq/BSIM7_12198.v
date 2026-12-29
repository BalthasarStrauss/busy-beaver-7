(* BSIM7_12198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5294254748985 ops=36569452 p=3 *)
Lemma bsim_12198_00 : halts (TM_from_str "1RB0RB_1RC1RG_1LD1RA_1RA1RE_0RF1LE_---0LC_1RD0RA") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 36569468). vm_cast_no_check (eq_refl (Some true)). Qed.
