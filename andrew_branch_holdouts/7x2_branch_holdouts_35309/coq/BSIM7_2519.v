(* BSIM7_2519.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906547493502 ops=17202070 p=12 *)
Lemma bsim_2519_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0LD_0LA0RA_1LD1LF_0LE1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17202086). vm_cast_no_check (eq_refl (Some true)). Qed.
