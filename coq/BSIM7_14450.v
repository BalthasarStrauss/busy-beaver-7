(* BSIM7_14450.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18992163407167 ops=23573469 p=4 *)
Lemma bsim_14450_00 : halts (TM_from_str "1RB---_0RC1RG_1LD0RD_0RE0LA_0LF1LE_1RA0LE_1LE0RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23573485). vm_cast_no_check (eq_refl (Some true)). Qed.
