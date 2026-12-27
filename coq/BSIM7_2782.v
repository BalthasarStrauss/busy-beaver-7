(* BSIM7_2782.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082634962811 ops=34905146 p=12 *)
Lemma bsim_2782_00 : halts (TM_from_str "1RB0RA_0LC0LE_1RA1LD_1LE0LF_0LC0RC_0LC1LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34905162). vm_cast_no_check (eq_refl (Some true)). Qed.
