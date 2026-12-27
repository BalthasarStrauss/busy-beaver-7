(* BSIM7_2825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128477809299553 ops=35362715 p=12 *)
Lemma bsim_2825_00 : halts (TM_from_str "1RB0LA_0RC0RF_0RD0LF_0RE0LE_1LA1RG_1RG---_1LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35362731). vm_cast_no_check (eq_refl (Some true)). Qed.
