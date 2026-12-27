(* BSIM7_2834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60428474766733 ops=35611493 p=12 *)
Lemma bsim_2834_00 : halts (TM_from_str "1RB1LA_0RC0RA_1RD0RE_1RE0LD_1LF0RG_---1LD_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35611509). vm_cast_no_check (eq_refl (Some true)). Qed.
