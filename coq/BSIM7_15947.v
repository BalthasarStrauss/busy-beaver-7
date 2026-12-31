(* BSIM7_15947.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85854234878095 ops=27853367 p=10 *)
Lemma bsim_15947_00 : halts (TM_from_str "1RB0LF_0RC1RA_1RD0RB_0LE1RG_0RA1RF_1LA0LF_0RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27853383). vm_cast_no_check (eq_refl (Some true)). Qed.
