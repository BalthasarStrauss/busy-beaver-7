(* BSIM7_7510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20488812627590 ops=23378627 p=12 *)
Lemma bsim_7510_00 : halts (TM_from_str "1RB1LE_0RC0RB_0RD1RB_0LE1RC_1LF1LG_0LA1LF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23378643). vm_cast_no_check (eq_refl (Some true)). Qed.
