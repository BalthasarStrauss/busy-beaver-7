(* BSIM7_11984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54372307754097 ops=26360999 p=10 *)
Lemma bsim_11984_00 : halts (TM_from_str "1RB1LE_0RC1RB_1RD1RF_1LA1RG_1LA1RF_0RB0LA_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26361015). vm_cast_no_check (eq_refl (Some true)). Qed.
