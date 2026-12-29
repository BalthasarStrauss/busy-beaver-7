(* BSIM7_4640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59786871301 ops=54178615 p=12 *)
Lemma bsim_4640_00 : halts (TM_from_str "1RB0RE_1LC1RD_---1LA_0RB1RA_1LF1RE_1RF0LG_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54178631). vm_cast_no_check (eq_refl (Some true)). Qed.
