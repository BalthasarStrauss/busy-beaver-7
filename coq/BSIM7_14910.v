(* BSIM7_14910.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14910) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57049697757 ops=26147882 p=12 *)
Lemma bsim_14910_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RG1RD_---1RE_1LF1LA_0LB1LF_0LE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147898). vm_cast_no_check (eq_refl (Some true)). Qed.
