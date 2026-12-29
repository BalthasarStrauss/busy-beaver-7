(* BSIM7_14798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76355859187 ops=25492492 p=12 *)
Lemma bsim_14798_00 : halts (TM_from_str "1RB0RD_0RC1RE_0LD1RA_1LE1LC_0RG1LF_1LB1LD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25492508). vm_cast_no_check (eq_refl (Some true)). Qed.
