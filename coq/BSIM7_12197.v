(* BSIM7_12197.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12197) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47666936111719 ops=36370321 p=12 *)
Lemma bsim_12197_00 : halts (TM_from_str "1RB0RF_1LC0RE_1RA0LD_0LC1LD_0RD1RA_0RG0RE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36370337). vm_cast_no_check (eq_refl (Some true)). Qed.
