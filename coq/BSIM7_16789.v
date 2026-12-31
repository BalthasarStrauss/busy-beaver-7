(* BSIM7_16789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176997703 ops=21075843 p=12 *)
Lemma bsim_16789_00 : halts (TM_from_str "1RB0LG_1LC0RA_---1LD_1LE1RD_0LF1LA_1RF0RD_0LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075859). vm_cast_no_check (eq_refl (Some true)). Qed.
