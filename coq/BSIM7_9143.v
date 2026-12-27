(* BSIM7_9143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63210994878291 ops=30169077 p=12 *)
Lemma bsim_9143_00 : halts (TM_from_str "1RB0LA_1RC1RB_1LD1RE_0LG1LA_---1RF_0RG0LE_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30169093). vm_cast_no_check (eq_refl (Some true)). Qed.
