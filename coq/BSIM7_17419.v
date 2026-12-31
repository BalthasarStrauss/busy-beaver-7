(* BSIM7_17419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70652814616468 ops=24083872 p=12 *)
Lemma bsim_17419_00 : halts (TM_from_str "1RB0LA_1RC1RG_1RD0RF_0LE0RE_1RC1LA_1LD1LC_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24083888). vm_cast_no_check (eq_refl (Some true)). Qed.
