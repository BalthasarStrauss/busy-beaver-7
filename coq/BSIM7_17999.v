(* BSIM7_17999.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17999) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49264783632 ops=20974339 p=12 *)
Lemma bsim_17999_00 : halts (TM_from_str "1RB1RC_0LC0RF_0RA1LD_1RE0LA_0LB1RD_1LE1RG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20974355). vm_cast_no_check (eq_refl (Some true)). Qed.
