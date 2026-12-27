(* BSIM7_2592.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91129707913505 ops=27625149 p=10 *)
Lemma bsim_2592_00 : halts (TM_from_str "1RB1RG_1LC---_1LE0LD_0RB0LE_1LF0LC_1RA0LA_0RA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27625165). vm_cast_no_check (eq_refl (Some true)). Qed.
