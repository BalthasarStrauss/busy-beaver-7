(* BSIM7_14603.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35253567974474 ops=24495657 p=12 *)
Lemma bsim_14603_00 : halts (TM_from_str "1RB0RA_1RC0RF_0RD1RF_1RE1RE_1LF1RG_1RA0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24495673). vm_cast_no_check (eq_refl (Some true)). Qed.
