(* BSIM7_6648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30337010140344 ops=20739308 p=12 *)
Lemma bsim_6648_00 : halts (TM_from_str "1RB0LG_1RC1RB_0LD1RE_1LA1LE_0LF0LD_1LD0RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20739324). vm_cast_no_check (eq_refl (Some true)). Qed.
