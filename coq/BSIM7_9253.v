(* BSIM7_9253.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=205864819529946 ops=41518742 p=12 *)
Lemma bsim_9253_00 : halts (TM_from_str "1RB0LF_1LC0LD_0LA1LD_0LE0RE_1RA1LB_1LG1RE_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41518758). vm_cast_no_check (eq_refl (Some true)). Qed.
