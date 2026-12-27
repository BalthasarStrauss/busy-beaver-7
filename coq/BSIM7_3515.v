(* BSIM7_3515.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3515) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27404774225 ops=26658954 p=8 *)
Lemma bsim_3515_00 : halts (TM_from_str "1RB1RD_1RC0RE_1LD1RF_1LB1LE_0RA0LC_0RG0LB_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26658970). vm_cast_no_check (eq_refl (Some true)). Qed.
