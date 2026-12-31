(* BSIM7_15759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18025812157 ops=20256662 p=8 *)
Lemma bsim_15759_00 : halts (TM_from_str "1RB1LF_0RC---_0RD1LF_0LE1RA_1LF0RG_1RE0LA_1LE0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20256678). vm_cast_no_check (eq_refl (Some true)). Qed.
