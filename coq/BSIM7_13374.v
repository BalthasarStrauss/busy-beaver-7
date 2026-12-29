(* BSIM7_13374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45402010428 ops=28895664 p=12 *)
Lemma bsim_13374_00 : halts (TM_from_str "1RB1RC_1LC1RD_1RA0LB_1RE1LC_0LG1LF_1LE0RB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28895680). vm_cast_no_check (eq_refl (Some true)). Qed.
