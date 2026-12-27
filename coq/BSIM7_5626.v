(* BSIM7_5626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38055404181332 ops=33182849 p=12 *)
Lemma bsim_5626_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_1LE---_1LF0LD_1LG0LE_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33182865). vm_cast_no_check (eq_refl (Some true)). Qed.
