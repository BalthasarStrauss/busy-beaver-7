(* BSIM7_4752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76140029841 ops=57698021 p=12 *)
Lemma bsim_4752_00 : halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1LC0LE_1LF1LE_1RG0LB_0LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57698037). vm_cast_no_check (eq_refl (Some true)). Qed.
