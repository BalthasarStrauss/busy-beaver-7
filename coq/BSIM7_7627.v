(* BSIM7_7627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45821432037 ops=26271430 p=12 *)
Lemma bsim_7627_00 : halts (TM_from_str "1RB0LE_1LC1RA_0RE1LD_0LE1LC_1LF1LA_1RG0LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26271446). vm_cast_no_check (eq_refl (Some true)). Qed.
