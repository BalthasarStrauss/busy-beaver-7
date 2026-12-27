(* BSIM7_5782.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=290820994368845 ops=26892657 p=12 *)
Lemma bsim_5782_00 : halts (TM_from_str "1RB0RF_1LC1RE_0LG0LD_0LE1LC_1RE0RA_1LD1RF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26892673). vm_cast_no_check (eq_refl (Some true)). Qed.
