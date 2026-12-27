(* BSIM7_5990.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122601536734 ops=31526718 p=8 *)
Lemma bsim_5990_00 : halts (TM_from_str "1RB0LG_0LC1RC_1LA0RD_1LE0RF_0LF---_1LA1LF_0LD1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31526734). vm_cast_no_check (eq_refl (Some true)). Qed.
