(* BSIM7_13288.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13650192076679 ops=41685630 p=10 *)
Lemma bsim_13288_00 : halts (TM_from_str "1RB1LE_0RC1LD_1LA---_0RG0LE_0LA1LF_1RG0LB_1LE1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41685646). vm_cast_no_check (eq_refl (Some true)). Qed.
