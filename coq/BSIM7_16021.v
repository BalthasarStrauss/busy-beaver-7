(* BSIM7_16021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2995555123247 ops=26491116 p=12 *)
Lemma bsim_16021_00 : halts (TM_from_str "1RB0RE_1LC0RA_1LE0RD_1LF1LB_1RF0LB_1RD0RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26491132). vm_cast_no_check (eq_refl (Some true)). Qed.
