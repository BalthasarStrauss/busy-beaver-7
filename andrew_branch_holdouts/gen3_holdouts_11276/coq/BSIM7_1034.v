(* BSIM7_1034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95893062739 ops=55979775 p=12 *)
Lemma bsim_1034_00 : halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_1LG1RD_---1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55979791). vm_cast_no_check (eq_refl (Some true)). Qed.
