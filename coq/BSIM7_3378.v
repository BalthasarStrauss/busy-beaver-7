(* BSIM7_3378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7071241680708 ops=38655083 p=8 *)
Lemma bsim_3378_00 : halts (TM_from_str "1RB0RC_0LC0RA_0LD1LC_1RA1LE_1LG0LF_1LC1LB_---0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38655099). vm_cast_no_check (eq_refl (Some true)). Qed.
