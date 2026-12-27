(* BSIM7_9013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131922263707805 ops=41359253 p=12 *)
Lemma bsim_9013_00 : halts (TM_from_str "1RB1LG_0RC1RA_1RD0RA_0RE0RG_1LF0LE_0RA0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41359269). vm_cast_no_check (eq_refl (Some true)). Qed.
