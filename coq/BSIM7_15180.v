(* BSIM7_15180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45769226665 ops=26252126 p=12 *)
Lemma bsim_15180_00 : halts (TM_from_str "1RB1RG_1RC1RE_1LD1RE_---0LC_1LF0RB_1RA1LE_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26252142). vm_cast_no_check (eq_refl (Some true)). Qed.
