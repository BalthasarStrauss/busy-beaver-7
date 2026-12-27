(* BSIM7_7228.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7228) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69233523621990 ops=21567201 p=8 *)
Lemma bsim_7228_00 : halts (TM_from_str "1RB1RE_1RC0RA_1LD0RG_1RF0LE_0LC0RD_0RB1RD_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21567217). vm_cast_no_check (eq_refl (Some true)). Qed.
