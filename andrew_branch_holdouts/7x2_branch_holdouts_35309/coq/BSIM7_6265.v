(* BSIM7_6265.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11725759551 ops=106354181 p=11 *)
Lemma bsim_6265_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_0LG---_1RB1LE") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 106354197). vm_cast_no_check (eq_refl (Some true)). Qed.
