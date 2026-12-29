(* BSIM7_11956.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11956) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30254050604665 ops=23110949 p=12 *)
Lemma bsim_11956_00 : halts (TM_from_str "1RB1RD_1RC0RE_1LC0RA_1LE1RF_0LA0LE_1RG---_1LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23110965). vm_cast_no_check (eq_refl (Some true)). Qed.
