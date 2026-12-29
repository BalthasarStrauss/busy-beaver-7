(* BSIM7_11853.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48377425813345 ops=30317511 p=12 *)
Lemma bsim_11853_00 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1RB1RD_1LG---_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30317527). vm_cast_no_check (eq_refl (Some true)). Qed.
