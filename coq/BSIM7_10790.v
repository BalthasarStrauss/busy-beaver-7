(* BSIM7_10790.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10790) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=213419254122 ops=45277718 p=12 *)
Lemma bsim_10790_00 : halts (TM_from_str "1RB0LF_1RC1LC_1LD1RG_0RE0RB_---1LF_1LB1LA_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45277734). vm_cast_no_check (eq_refl (Some true)). Qed.
