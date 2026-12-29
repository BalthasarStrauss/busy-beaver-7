(* BSIM7_1843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1948726887770 ops=6243604 p=12 *)
Lemma bsim_1843_00 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE0RD_1LF1RD_0RB---_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6243620). vm_cast_no_check (eq_refl (Some true)). Qed.
