(* BSIM7_3318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57901233450619 ops=36005639 p=12 *)
Lemma bsim_3318_00 : halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB1LG_0LD0RC_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36005655). vm_cast_no_check (eq_refl (Some true)). Qed.
