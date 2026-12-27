(* BSIM7_8300.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8300) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141143910781 ops=39016422 p=12 *)
Lemma bsim_8300_00 : halts (TM_from_str "1RB1RF_1LC1LA_---0LD_0LE1RG_1RF1LB_1LG0RA_1RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39016438). vm_cast_no_check (eq_refl (Some true)). Qed.
