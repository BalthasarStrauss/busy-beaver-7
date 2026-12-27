(* BSIM7_8074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19781881454507 ops=31774326 p=12 *)
Lemma bsim_8074_00 : halts (TM_from_str "1RB1LC_0RC0RB_1LD1RB_1LE0LG_0LA1LF_0LB0LD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31774342). vm_cast_no_check (eq_refl (Some true)). Qed.
