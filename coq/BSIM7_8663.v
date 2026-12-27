(* BSIM7_8663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=269495957935 ops=40312636 p=10 *)
Lemma bsim_8663_00 : halts (TM_from_str "1RB0RG_1RC1LD_0LB---_1LF1LE_1LF1RA_1RE0LB_1RD1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40312652). vm_cast_no_check (eq_refl (Some true)). Qed.
