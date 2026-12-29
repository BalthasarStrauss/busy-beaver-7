(* BSIM7_15154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40790323432339 ops=25066845 p=12 *)
Lemma bsim_15154_00 : halts (TM_from_str "1RB1LF_1LC0RE_0LF0LD_1LA0LG_1RB0RE_0LA0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25066861). vm_cast_no_check (eq_refl (Some true)). Qed.
