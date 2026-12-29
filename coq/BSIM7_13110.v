(* BSIM7_13110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30277492287795 ops=40496479 p=8 *)
Lemma bsim_13110_00 : halts (TM_from_str "1RB1LA_0RC1LC_1RD0LA_1LE1RF_---1LA_1RE0RG_0LA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496495). vm_cast_no_check (eq_refl (Some true)). Qed.
