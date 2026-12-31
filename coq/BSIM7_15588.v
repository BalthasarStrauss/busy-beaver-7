(* BSIM7_15588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29922476330110 ops=25788596 p=12 *)
Lemma bsim_15588_00 : halts (TM_from_str "1RB1LB_1RC1LD_1LA0RC_1LE0LA_0LB0RF_0RG1RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25788612). vm_cast_no_check (eq_refl (Some true)). Qed.
