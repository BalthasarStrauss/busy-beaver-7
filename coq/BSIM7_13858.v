(* BSIM7_13858.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13858) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24664278628862 ops=22758071 p=12 *)
Lemma bsim_13858_00 : halts (TM_from_str "1RB0RA_0RC1RA_1LD1LG_1RD1LE_---1LF_1RF0LC_0RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22758087). vm_cast_no_check (eq_refl (Some true)). Qed.
