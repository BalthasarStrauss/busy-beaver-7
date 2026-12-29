(* BSIM7_12825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24521152591418 ops=26545717 p=12 *)
Lemma bsim_12825_00 : halts (TM_from_str "1RB0LF_1RC0RA_0LD1RG_1LA1LE_1LC0RA_1LC---_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26545733). vm_cast_no_check (eq_refl (Some true)). Qed.
