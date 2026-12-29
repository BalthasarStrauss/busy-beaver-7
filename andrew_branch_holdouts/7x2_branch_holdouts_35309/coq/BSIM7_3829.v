(* BSIM7_3829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37291650646923 ops=32827973 p=12 *)
Lemma bsim_3829_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LA1LE_1LE1LC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32827989). vm_cast_no_check (eq_refl (Some true)). Qed.
