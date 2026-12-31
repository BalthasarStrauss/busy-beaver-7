(* BSIM7_15932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60780755291 ops=27756167 p=12 *)
Lemma bsim_15932_00 : halts (TM_from_str "1RB0LF_0LC1LD_1LE1LD_1LC1RA_1RF1LB_---1RG_0RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27756183). vm_cast_no_check (eq_refl (Some true)). Qed.
