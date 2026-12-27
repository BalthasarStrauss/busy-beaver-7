(* BSIM7_9859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78191120772736 ops=43156840 p=12 *)
Lemma bsim_9859_00 : halts (TM_from_str "1RB0LB_1LC0RE_1LA0RD_---1RC_1RG1RF_0RB1LB_1RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43156856). vm_cast_no_check (eq_refl (Some true)). Qed.
