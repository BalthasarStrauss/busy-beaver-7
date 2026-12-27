(* BSIM7_11029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31032146329306 ops=22269101 p=12 *)
Lemma bsim_11029_00 : halts (TM_from_str "1RB1LF_1LC1RD_1LD1LA_---0RE_1LB1RE_1LG0LA_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22269117). vm_cast_no_check (eq_refl (Some true)). Qed.
