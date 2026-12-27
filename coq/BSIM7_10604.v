(* BSIM7_10604.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101417656518 ops=28360920 p=12 *)
Lemma bsim_10604_00 : halts (TM_from_str "1RB0LC_0RC1RC_1RD1RA_1LE1RD_---0LF_1LA1LG_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28360936). vm_cast_no_check (eq_refl (Some true)). Qed.
