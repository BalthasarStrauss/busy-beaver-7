(* BSIM7_16758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46376545366 ops=22927408 p=12 *)
Lemma bsim_16758_00 : halts (TM_from_str "1RB1RD_1RC1RA_1LD0RB_1RF1LE_---0LF_1LG1LA_0RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22927424). vm_cast_no_check (eq_refl (Some true)). Qed.
