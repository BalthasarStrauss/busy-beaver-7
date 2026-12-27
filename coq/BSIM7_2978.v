(* BSIM7_2978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24521152591419 ops=26545717 p=12 *)
Lemma bsim_2978_00 : halts (TM_from_str "1RB0LE_1RC0RA_0LD1RG_1LA1LE_1LC0RF_---0LE_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26545733). vm_cast_no_check (eq_refl (Some true)). Qed.
