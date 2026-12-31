(* BSIM7_17119.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21355656459165 ops=23756505 p=7 *)
Lemma bsim_17119_00 : halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_0RD1LA_0LE1RG_---0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23756521). vm_cast_no_check (eq_refl (Some true)). Qed.
