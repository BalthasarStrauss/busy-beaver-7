(* BSIM7_16871.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36602029333 ops=23227628 p=12 *)
Lemma bsim_16871_00 : halts (TM_from_str "1RB1RC_1LA0RD_0RG1LD_0LF1RE_---1LF_1RA0LG_1LD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
