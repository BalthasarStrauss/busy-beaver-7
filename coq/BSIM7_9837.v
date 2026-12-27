(* BSIM7_9837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9380118560375 ops=43093006 p=4 *)
Lemma bsim_9837_00 : halts (TM_from_str "1RB1LE_0RC0LG_1RD0LA_0LA0RB_0LC1LF_0LC---_1LB1LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 43093022). vm_cast_no_check (eq_refl (Some true)). Qed.
