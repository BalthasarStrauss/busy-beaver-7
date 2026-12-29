(* BSIM7_13449.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29189659675239 ops=40496479 p=8 *)
Lemma bsim_13449_00 : halts (TM_from_str "1RB1LE_0RC0RC_1RD0LA_1LA1RF_0LA1LE_1RG0RD_---1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496495). vm_cast_no_check (eq_refl (Some true)). Qed.
