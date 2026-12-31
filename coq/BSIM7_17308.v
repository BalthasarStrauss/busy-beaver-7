(* BSIM7_17308.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112275843064404 ops=20306528 p=12 *)
Lemma bsim_17308_00 : halts (TM_from_str "1RB1RG_1RC1LA_0RD1RE_0LE1RD_1LF0RA_1RA0LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
