(* BSIM7_15774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8831861420529 ops=21402827 p=12 *)
Lemma bsim_15774_00 : halts (TM_from_str "1RB0LC_1LA0RA_1RD0LA_1RE---_1LE0RF_1RG1RA_1RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21402843). vm_cast_no_check (eq_refl (Some true)). Qed.
