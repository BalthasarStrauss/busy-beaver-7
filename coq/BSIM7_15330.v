(* BSIM7_15330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79448814945547 ops=24392619 p=12 *)
Lemma bsim_15330_00 : halts (TM_from_str "1RB0RA_1LC1LF_1RA1LD_0LE0LG_1LC1LG_---1RA_1RF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24392635). vm_cast_no_check (eq_refl (Some true)). Qed.
