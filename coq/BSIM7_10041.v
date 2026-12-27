(* BSIM7_10041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203143821229843 ops=43740792 p=12 *)
Lemma bsim_10041_00 : halts (TM_from_str "1RB0LG_0RC1LE_1LD1RF_1RD1LB_0LA0LB_0RC0RF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
