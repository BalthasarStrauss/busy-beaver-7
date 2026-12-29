(* BSIM7_14422.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14422) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22213005551573 ops=21309489 p=10 *)
Lemma bsim_14422_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_1LE0LG_0LA0RA_1LC---_0LC0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21309505). vm_cast_no_check (eq_refl (Some true)). Qed.
