(* BSIM7_5913.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760703816773 ops=20760785 p=12 *)
Lemma bsim_5913_00 : halts (TM_from_str "1RB0RG_1RC---_1RD1LA_0RE1RF_0LF1RE_1LG0RB_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.
