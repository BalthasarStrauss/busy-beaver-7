(* BSIM7_8345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57115375792 ops=39144306 p=8 *)
Lemma bsim_8345_00 : halts (TM_from_str "1RB0LE_1LC0RA_1RF1LD_1LA0LG_1RA1LF_---1LB_1RB0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39144322). vm_cast_no_check (eq_refl (Some true)). Qed.
