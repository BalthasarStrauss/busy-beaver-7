(* BSIM7_1552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61572743431054 ops=22086657 p=12 *)
Lemma bsim_1552_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LD1RG_0RF0LE_---1LF_1LC0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086673). vm_cast_no_check (eq_refl (Some true)). Qed.
