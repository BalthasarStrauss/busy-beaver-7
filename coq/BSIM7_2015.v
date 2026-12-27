(* BSIM7_2015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56880064400 ops=29011081 p=12 *)
Lemma bsim_2015_00 : halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA1RB_1LF0LD_1RG1LE_0RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29011097). vm_cast_no_check (eq_refl (Some true)). Qed.
