(* BSIM7_4148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31103302501145 ops=20295482 p=9 *)
Lemma bsim_4148_00 : halts (TM_from_str "1RB1RG_1LC1RE_0RD0LC_1LB1LA_---0RF_0RA1RF_1RC0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20295498). vm_cast_no_check (eq_refl (Some true)). Qed.
