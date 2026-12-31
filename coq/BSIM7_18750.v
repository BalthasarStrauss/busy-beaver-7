(* BSIM7_18750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56137904865564 ops=24749748 p=12 *)
Lemma bsim_18750_00 : halts (TM_from_str "1RB0LE_0LC1RF_0RA1LD_1RA0LG_0LD1LE_0RB0RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24749764). vm_cast_no_check (eq_refl (Some true)). Qed.
