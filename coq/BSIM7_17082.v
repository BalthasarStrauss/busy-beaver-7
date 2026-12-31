(* BSIM7_17082.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17082) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28453721187 ops=23029761 p=12 *)
Lemma bsim_17082_00 : halts (TM_from_str "1RB1LF_1LC1LD_1RB0LB_1LE1RD_---1LF_1LA0RG_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029777). vm_cast_no_check (eq_refl (Some true)). Qed.
