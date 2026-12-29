(* BSIM7_14673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15527414987058 ops=21413565 p=12 *)
Lemma bsim_14673_00 : halts (TM_from_str "1RB0LE_1LB0LC_1LD1RF_1LE0LG_1LA0RB_0RC0RF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21413581). vm_cast_no_check (eq_refl (Some true)). Qed.
