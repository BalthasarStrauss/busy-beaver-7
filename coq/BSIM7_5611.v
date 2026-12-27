(* BSIM7_5611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37106825546460 ops=31430400 p=10 *)
Lemma bsim_5611_00 : halts (TM_from_str "1RB0RC_1LC1LB_1RE1LD_1LC1RF_0RD0RA_1RG0LF_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31430416). vm_cast_no_check (eq_refl (Some true)). Qed.
