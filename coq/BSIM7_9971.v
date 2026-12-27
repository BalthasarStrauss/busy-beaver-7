(* BSIM7_9971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76359390556824 ops=43597354 p=12 *)
Lemma bsim_9971_00 : halts (TM_from_str "1RB1LA_1RC0LD_0LA0RC_1LF1LE_1LB0LA_1LC1LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43597370). vm_cast_no_check (eq_refl (Some true)). Qed.
