(* BSIM7_3464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181608726274921 ops=20147005 p=12 *)
Lemma bsim_3464_00 : halts (TM_from_str "1RB1LD_1RC1RF_1LD1RE_1RB0LE_0LG1LA_0RB0RC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20147021). vm_cast_no_check (eq_refl (Some true)). Qed.
