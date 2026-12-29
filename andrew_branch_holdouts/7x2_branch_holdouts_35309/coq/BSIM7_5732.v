(* BSIM7_5732.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060109891 ops=88783930 p=9 *)
Lemma bsim_5732_00 : halts (TM_from_str "1RB0LG_1LC0RF_0RD1LC_---1LE_1LA1RE_0LC0RE_1RG1LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
