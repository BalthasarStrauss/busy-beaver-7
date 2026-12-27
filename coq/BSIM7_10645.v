(* BSIM7_10645.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10645) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107752428233574 ops=33550424 p=10 *)
Lemma bsim_10645_00 : halts (TM_from_str "1RB1LD_1RC1RA_1LD0RB_1RB1LE_0RG0RF_1LG0LA_---0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33550440). vm_cast_no_check (eq_refl (Some true)). Qed.
