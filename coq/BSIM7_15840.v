(* BSIM7_15840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9322893376869 ops=27607316 p=8 *)
Lemma bsim_15840_00 : halts (TM_from_str "1RB1LG_0RC0RF_0RD0RA_1LE1LB_1LF---_1RC0LE_0LA0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27607332). vm_cast_no_check (eq_refl (Some true)). Qed.
