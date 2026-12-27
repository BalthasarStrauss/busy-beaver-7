(* BSIM7_1815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97844899875920 ops=26514875 p=10 *)
Lemma bsim_1815_00 : halts (TM_from_str "1RB1LF_1RC0LB_1RD0RF_1RE0RB_0LA1RG_1LE1LB_---0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26514891). vm_cast_no_check (eq_refl (Some true)). Qed.
