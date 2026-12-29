(* BSIM7_15093.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15093) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240722629 ops=26166416 p=12 *)
Lemma bsim_15093_00 : halts (TM_from_str "1RB0LG_1RC1LC_1LD0RE_1RC1RE_1RF1LE_---1RA_0RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
