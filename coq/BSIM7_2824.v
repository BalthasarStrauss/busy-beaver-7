(* BSIM7_2824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97220908347851 ops=35322936 p=12 *)
Lemma bsim_2824_00 : halts (TM_from_str "1RB1LG_1RC0LE_1LD0RC_1LF1LB_1LC1RC_0LA---_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35322952). vm_cast_no_check (eq_refl (Some true)). Qed.
