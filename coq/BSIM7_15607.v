(* BSIM7_15607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6001434790770 ops=26788301 p=8 *)
Lemma bsim_15607_00 : halts (TM_from_str "1RB1LE_1LC0RA_1LD0LC_1LE0LB_1RB0LF_0LG---_0LD0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26788317). vm_cast_no_check (eq_refl (Some true)). Qed.
