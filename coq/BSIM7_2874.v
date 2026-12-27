(* BSIM7_2874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96322046968550 ops=35899155 p=12 *)
Lemma bsim_2874_00 : halts (TM_from_str "1RB1RE_1RC0LE_1LD1LD_---0RA_1RF1LF_1LG1RD_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35899171). vm_cast_no_check (eq_refl (Some true)). Qed.
