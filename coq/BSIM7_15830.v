(* BSIM7_15830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41606300017181 ops=27540036 p=9 *)
Lemma bsim_15830_00 : halts (TM_from_str "1RB0RF_0RC1RC_1LD1RE_1LE---_1RF1LE_1RG0LF_0RA0LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27540052). vm_cast_no_check (eq_refl (Some true)). Qed.
