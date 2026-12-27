(* BSIM7_10368.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=440009609249123 ops=44164174 p=12 *)
Lemma bsim_10368_00 : halts (TM_from_str "1RB0LA_0RC0RF_1LD0RC_1LE0RE_1RA0LE_1RG1RC_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44164190). vm_cast_no_check (eq_refl (Some true)). Qed.
