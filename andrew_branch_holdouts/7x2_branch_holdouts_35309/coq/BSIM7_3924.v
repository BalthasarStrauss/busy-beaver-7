(* BSIM7_3924.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1017759719 ops=35963095 p=12 *)
Lemma bsim_3924_00 : ~ halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LG_1LC0LF_1LA0LA_---1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 35963111). vm_cast_no_check (eq_refl (Some false)). Qed.
