(* BSIM7_2685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3093321259463 ops=19990766 p=12 *)
Lemma bsim_2685_00 : halts (TM_from_str "1RB1LD_1RC---_1RD1LE_0LA0RC_0RD1LF_1LB0LG_1LC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 19990782). vm_cast_no_check (eq_refl (Some true)). Qed.
