(* BSIM7_7854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=227839233049001 ops=32569060 p=12 *)
Lemma bsim_7854_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1RF0RA_0LC0RE_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32569076). vm_cast_no_check (eq_refl (Some true)). Qed.
