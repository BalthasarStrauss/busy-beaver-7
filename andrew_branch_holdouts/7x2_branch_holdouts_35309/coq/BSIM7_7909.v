(* BSIM7_7909.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7909) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1260709819765 ops=865027205 p=6 *)
Lemma bsim_7909_00 : halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1RE---_1RG1RF_0RG0RD_1LA0RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 865027221). vm_cast_no_check (eq_refl (Some true)). Qed.
