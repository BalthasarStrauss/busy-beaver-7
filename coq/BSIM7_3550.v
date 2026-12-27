(* BSIM7_3550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122472482165 ops=31407356 p=8 *)
Lemma bsim_3550_00 : halts (TM_from_str "1RB0LG_0RC1RF_1LD0RE_0LE---_1LA1LE_1LA0RC_0LC1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31407372). vm_cast_no_check (eq_refl (Some true)). Qed.
