(* BSIM7_15736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50227367898330 ops=27274658 p=12 *)
Lemma bsim_15736_00 : halts (TM_from_str "1RB1LD_1RC1LF_1LA0RC_1LE0LE_1LB1RB_1LG0LA_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27274674). vm_cast_no_check (eq_refl (Some true)). Qed.
