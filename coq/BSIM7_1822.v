(* BSIM7_1822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11728191138196 ops=26562539 p=12 *)
Lemma bsim_1822_00 : halts (TM_from_str "1RB0RE_1LC0RG_1LD1LC_1RA0LC_1RF1RA_1RD0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26562555). vm_cast_no_check (eq_refl (Some true)). Qed.
