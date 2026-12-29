(* BSIM7_13322.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4582746543833 ops=22802720 p=12 *)
Lemma bsim_13322_00 : halts (TM_from_str "1RB1LC_0LA0RG_1RD0LE_---1RA_0LF1LF_1LA1RC_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22802736). vm_cast_no_check (eq_refl (Some true)). Qed.
