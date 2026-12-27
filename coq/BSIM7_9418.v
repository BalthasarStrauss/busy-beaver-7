(* BSIM7_9418.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200777977768103 ops=42305429 p=10 *)
Lemma bsim_9418_00 : halts (TM_from_str "1RB0LF_1RC1RD_0RD0LE_1LE0RE_0LA0RA_0LC1LG_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42305445). vm_cast_no_check (eq_refl (Some true)). Qed.
