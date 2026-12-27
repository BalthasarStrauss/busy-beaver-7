(* BSIM7_9860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78191158056252 ops=43156840 p=12 *)
Lemma bsim_9860_00 : halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_---0LE_1RC0RE_1RE1RG_0RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43156856). vm_cast_no_check (eq_refl (Some true)). Qed.
