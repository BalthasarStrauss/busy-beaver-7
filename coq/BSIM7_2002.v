(* BSIM7_2002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90796965377 ops=28879666 p=12 *)
Lemma bsim_2002_00 : halts (TM_from_str "1RB0LG_1RC0RA_1LD1LA_1RF1LE_1RD1LC_---1RE_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28879682). vm_cast_no_check (eq_refl (Some true)). Qed.
