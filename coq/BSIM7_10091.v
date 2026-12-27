(* BSIM7_10091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22679507298367 ops=24459023 p=8 *)
Lemma bsim_10091_00 : halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1RD1LE_0RB0LF_1RA1RG_0RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24459039). vm_cast_no_check (eq_refl (Some true)). Qed.
