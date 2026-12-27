(* BSIM7_8255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7071260955966 ops=38655083 p=8 *)
Lemma bsim_8255_00 : halts (TM_from_str "1RB0RC_0LC0RA_0LD1LC_1RE1LF_1RB1LB_1LG0LE_---0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38655099). vm_cast_no_check (eq_refl (Some true)). Qed.
