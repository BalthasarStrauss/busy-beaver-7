(* BSIM7_9251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30277529757699 ops=41514173 p=8 *)
Lemma bsim_9251_00 : halts (TM_from_str "1RB0LC_1LC1RE_1RD1LC_0RA1LA_1RG0RF_0LC1RE_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514189). vm_cast_no_check (eq_refl (Some true)). Qed.
