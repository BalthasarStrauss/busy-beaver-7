(* BSIM7_2355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10712174167 ops=14126263 p=8 *)
Lemma bsim_2355_00 : halts (TM_from_str "1RB1LF_0RC0RG_1LD0RA_1RE1LE_---1LA_0LA0LB_1RC0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 14126279). vm_cast_no_check (eq_refl (Some true)). Qed.
