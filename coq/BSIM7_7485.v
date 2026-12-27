(* BSIM7_7485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668944533 ops=23029761 p=12 *)
Lemma bsim_7485_00 : halts (TM_from_str "1RB0LB_1LA1LC_1LD1RC_---1LE_0LG0RF_1LB1RE_0RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029777). vm_cast_no_check (eq_refl (Some true)). Qed.
