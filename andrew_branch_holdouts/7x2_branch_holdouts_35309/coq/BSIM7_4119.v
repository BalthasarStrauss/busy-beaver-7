(* BSIM7_4119.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104248100062730 ops=44038995 p=12 *)
Lemma bsim_4119_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD0LF_0LA0RA_1LD0LG_0RA0LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44039011). vm_cast_no_check (eq_refl (Some true)). Qed.
