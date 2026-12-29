(* BSIM7_15201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30923853663118 ops=20781714 p=8 *)
Lemma bsim_15201_00 : halts (TM_from_str "1RB1LG_1RC0RC_1LD1RB_1LF0LE_---1LD_0LA1LG_0LC0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20781730). vm_cast_no_check (eq_refl (Some true)). Qed.
