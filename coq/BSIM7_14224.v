(* BSIM7_14224.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17239131010951 ops=20452604 p=10 *)
Lemma bsim_14224_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RF_1LE1RA_0LA0LE_0RD1RG_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20452620). vm_cast_no_check (eq_refl (Some true)). Qed.
