(* BSIM7_7114.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102370732466 ops=23618675 p=12 *)
Lemma bsim_7114_00 : halts (TM_from_str "1RB1LB_0LC1RF_1LF1LD_1RE0RA_1LA0LB_1RD0RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23618691). vm_cast_no_check (eq_refl (Some true)). Qed.
