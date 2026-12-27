(* BSIM7_7789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67857149688119 ops=30559580 p=10 *)
Lemma bsim_7789_00 : halts (TM_from_str "1RB---_0RC1LE_1LD0RB_0LB0LF_0LA1LF_1RD1LG_0LD1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30559596). vm_cast_no_check (eq_refl (Some true)). Qed.
