(* BSIM7_13293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134731022839996 ops=20760798 p=12 *)
Lemma bsim_13293_00 : halts (TM_from_str "1RB0RB_1LC0RB_0LA1LD_0LE1LF_0RF1LE_1RB0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760814). vm_cast_no_check (eq_refl (Some true)). Qed.
