(* BSIM7_3313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=212811359911549 ops=35646392 p=9 *)
Lemma bsim_3313_00 : halts (TM_from_str "1RB1LD_0RC1RF_0LD1RG_1RE0LC_1LA0RA_---1RE_0RC0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35646408). vm_cast_no_check (eq_refl (Some true)). Qed.
