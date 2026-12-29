(* BSIM7_11680.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35906930435690 ops=20648695 p=12 *)
Lemma bsim_11680_00 : halts (TM_from_str "1RB1LF_0RC---_0LD0RD_1LE0LF_1RG0RA_1LC1RG_0RG1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20648711). vm_cast_no_check (eq_refl (Some true)). Qed.
