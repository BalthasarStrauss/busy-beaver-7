(* BSIM7_10679.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42968621866091 ops=40496479 p=8 *)
Lemma bsim_10679_00 : halts (TM_from_str "1RB1LF_0LC0RE_1RG0RD_1LA1RC_1RD1LA_0LA1RG_---1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496495). vm_cast_no_check (eq_refl (Some true)). Qed.
