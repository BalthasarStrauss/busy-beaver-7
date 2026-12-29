(* BSIM7_2384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22865109154111 ops=14899617 p=12 *)
Lemma bsim_2384_00 : halts (TM_from_str "1RB---_1LC0RB_1RD0LD_1LE1RB_1LF1LG_1LB1RD_0LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 14899633). vm_cast_no_check (eq_refl (Some true)). Qed.
