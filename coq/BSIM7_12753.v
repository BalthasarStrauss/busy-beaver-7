(* BSIM7_12753.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23684924095205 ops=37983300 p=6 *)
Lemma bsim_12753_00 : halts (TM_from_str "1RB1LD_1RC0LF_0LD1RF_1RE0LA_---1RB_1LE1RG_1LA0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37983316). vm_cast_no_check (eq_refl (Some true)). Qed.
