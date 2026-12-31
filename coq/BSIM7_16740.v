(* BSIM7_16740.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68505047950965 ops=22137689 p=10 *)
Lemma bsim_16740_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA0LB_1RF1LE_1LE1RG_0RA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22137705). vm_cast_no_check (eq_refl (Some true)). Qed.
