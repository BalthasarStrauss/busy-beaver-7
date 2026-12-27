(* BSIM7_4070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165444755178338 ops=27439687 p=12 *)
Lemma bsim_4070_00 : halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0LD_1LB0LG_1RG0LB_1LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27439703). vm_cast_no_check (eq_refl (Some true)). Qed.
