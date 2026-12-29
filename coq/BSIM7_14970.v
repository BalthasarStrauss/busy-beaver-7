(* BSIM7_14970.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79448842553605 ops=24392619 p=12 *)
Lemma bsim_14970_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1RD_1LA1LF_0LD0LF_1RG0LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24392635). vm_cast_no_check (eq_refl (Some true)). Qed.
