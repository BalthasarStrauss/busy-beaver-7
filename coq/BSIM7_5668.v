(* BSIM7_5668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109498161152812 ops=35883786 p=12 *)
Lemma bsim_5668_00 : halts (TM_from_str "1RB1LE_1LC0RB_1RE0LD_1LA0LA_1LF1RB_1RB1LG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35883802). vm_cast_no_check (eq_refl (Some true)). Qed.
