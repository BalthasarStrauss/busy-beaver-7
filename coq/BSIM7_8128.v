(* BSIM7_8128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134481408492089 ops=36179576 p=12 *)
Lemma bsim_8128_00 : halts (TM_from_str "1RB0LG_1RC1RD_1LD0RC_0RE0LE_1LF1RC_1RC1LA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36179592). vm_cast_no_check (eq_refl (Some true)). Qed.
