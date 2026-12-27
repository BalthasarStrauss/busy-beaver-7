(* BSIM7_10197.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10197) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84442501403085 ops=42990837 p=12 *)
Lemma bsim_10197_00 : halts (TM_from_str "1RB1LG_0LC1RA_1LF0RD_1LE0LC_0LC---_0LG1LD_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42990853). vm_cast_no_check (eq_refl (Some true)). Qed.
