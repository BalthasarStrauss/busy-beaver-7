(* BSIM7_15886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66994268911601 ops=25036470 p=12 *)
Lemma bsim_15886_00 : halts (TM_from_str "1RB0LB_1LC1RD_0LE1RA_1LA0RD_1LF1LE_1LD0LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25036486). vm_cast_no_check (eq_refl (Some true)). Qed.
