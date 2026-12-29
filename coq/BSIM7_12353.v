(* BSIM7_12353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107980105822 ops=32765396 p=12 *)
Lemma bsim_12353_00 : halts (TM_from_str "1RB0RE_0LC0RD_1LA1LB_1RE0RC_1LF1RB_0LG1LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32765412). vm_cast_no_check (eq_refl (Some true)). Qed.
