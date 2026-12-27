(* BSIM7_6453.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150698865251 ops=30550986 p=12 *)
Lemma bsim_6453_00 : halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_1RA1LE_1LF0RC_0RG0RE_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30551002). vm_cast_no_check (eq_refl (Some true)). Qed.
