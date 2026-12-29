(* BSIM7_12972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45498634938 ops=22960985 p=12 *)
Lemma bsim_12972_00 : halts (TM_from_str "1RB0RD_1LC1RC_---1RA_1RE1RF_0LD1RA_1LF0LG_1LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22961001). vm_cast_no_check (eq_refl (Some true)). Qed.
