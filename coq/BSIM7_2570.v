(* BSIM7_2570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4867856337479 ops=25172760 p=12 *)
Lemma bsim_2570_00 : halts (TM_from_str "1RB1LF_0LC0RA_1RD1LB_1LD0LE_1LA0LG_0RB---_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
