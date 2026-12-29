(* BSIM7_5490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148301834077 ops=87892665 p=10 *)
Lemma bsim_5490_00 : halts (TM_from_str "1RB0LG_1RC1LB_0RD0RE_1LA1LF_0RG0LB_1LE1RF_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87892681). vm_cast_no_check (eq_refl (Some true)). Qed.
