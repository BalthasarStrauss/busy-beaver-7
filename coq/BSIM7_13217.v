(* BSIM7_13217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=143662864232 ops=33391209 p=6 *)
Lemma bsim_13217_00 : halts (TM_from_str "1RB0LF_1LC1RF_0RD0LC_0LB0RE_1LF---_1RG0RD_1RA0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33391225). vm_cast_no_check (eq_refl (Some true)). Qed.
