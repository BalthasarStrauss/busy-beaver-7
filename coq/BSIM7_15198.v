(* BSIM7_15198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84387741057769 ops=20461269 p=8 *)
Lemma bsim_15198_00 : halts (TM_from_str "1RB1LB_0RC0LD_1RD0LA_1LE0RB_0LF1LD_1RE1LG_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20461285). vm_cast_no_check (eq_refl (Some true)). Qed.
