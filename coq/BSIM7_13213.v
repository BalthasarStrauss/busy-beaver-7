(* BSIM7_13213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28731005810400 ops=33065193 p=12 *)
Lemma bsim_13213_00 : halts (TM_from_str "1RB1LA_1RC1RG_1LD0RA_---1RE_1LF1LE_0LG0LC_1RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
