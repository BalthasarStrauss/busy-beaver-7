(* BSIM7_7420.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15227627709122 ops=21478371 p=9 *)
Lemma bsim_7420_00 : halts (TM_from_str "1RB0RG_1LC1RC_1LD0RD_---1RE_1RF0LF_1LG1RA_1LE0LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21478387). vm_cast_no_check (eq_refl (Some true)). Qed.
