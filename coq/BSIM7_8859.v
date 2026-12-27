(* BSIM7_8859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175922061783165 ops=40824850 p=8 *)
Lemma bsim_8859_00 : halts (TM_from_str "1RB1LG_0RC1LE_1LB0RD_1RC0LA_1LF---_0LA1LF_1RC1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40824866). vm_cast_no_check (eq_refl (Some true)). Qed.
