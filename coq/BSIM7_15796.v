(* BSIM7_15796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117165837335804 ops=24284666 p=12 *)
Lemma bsim_15796_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA1LC_0LF1LE_0LF---_1RF1LG_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24284682). vm_cast_no_check (eq_refl (Some true)). Qed.
