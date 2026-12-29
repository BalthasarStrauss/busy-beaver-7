(* BSIM7_11871.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583101746721 ops=31111467 p=12 *)
Lemma bsim_11871_00 : halts (TM_from_str "1RB1LE_0RC0RB_0LD1LA_1RE1LG_1LF0LC_1RD0RA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31111483). vm_cast_no_check (eq_refl (Some true)). Qed.
