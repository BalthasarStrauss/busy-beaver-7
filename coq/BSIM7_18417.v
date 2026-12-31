(* BSIM7_18417.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28863998637267 ops=20396444 p=10 *)
Lemma bsim_18417_00 : halts (TM_from_str "1RB0LF_0LC1RD_1LE1LA_0RC0RD_0LA---_1LF0LG_1LC1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20396460). vm_cast_no_check (eq_refl (Some true)). Qed.
