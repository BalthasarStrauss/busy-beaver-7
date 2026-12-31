(* BSIM7_18242.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18242) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39209576280 ops=22293003 p=12 *)
Lemma bsim_18242_00 : halts (TM_from_str "1RB1LB_1RC1RF_1LD1RE_0LA1LD_0RG0LA_1RB1LE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22293019). vm_cast_no_check (eq_refl (Some true)). Qed.
