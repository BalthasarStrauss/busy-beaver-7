(* BSIM7_8721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821398374999 ops=40496479 p=8 *)
Lemma bsim_8721_00 : halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1LB1RG_0LF0LA_---1LA_1RF0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496495). vm_cast_no_check (eq_refl (Some true)). Qed.
