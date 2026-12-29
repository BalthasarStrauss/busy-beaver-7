(* BSIM7_13018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168532503268549 ops=27471910 p=7 *)
Lemma bsim_13018_00 : halts (TM_from_str "1RB1LD_1LC0RG_0LE0LD_1LB---_1RE0LF_1LF0RA_1LC1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27471926). vm_cast_no_check (eq_refl (Some true)). Qed.
