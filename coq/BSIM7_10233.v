(* BSIM7_10233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=432391420877765 ops=43859510 p=11 *)
Lemma bsim_10233_00 : halts (TM_from_str "1RB0RC_0RC0RB_1RD0LA_0LE0RG_1LF1LE_1LB0LC_---0RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 43859526). vm_cast_no_check (eq_refl (Some true)). Qed.
