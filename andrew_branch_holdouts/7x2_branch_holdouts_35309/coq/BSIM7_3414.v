(* BSIM7_3414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1244859093 ops=30448433 p=12 *)
Lemma bsim_3414_00 : ~ halts (TM_from_str "1RB0LE_0LC0RE_1LA0RD_1LB0RB_0RD1LF_0LD1LG_0RF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 30448449). vm_cast_no_check (eq_refl (Some false)). Qed.
