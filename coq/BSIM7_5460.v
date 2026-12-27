(* BSIM7_5460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39785877947510 ops=34592991 p=8 *)
Lemma bsim_5460_00 : halts (TM_from_str "1RB1LG_1RC0RC_1LD1RC_1LE1RB_1RC0LF_0LA0LB_---1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34593007). vm_cast_no_check (eq_refl (Some true)). Qed.
