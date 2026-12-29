(* BSIM7_6404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50477038397 ops=120002342 p=4 *)
Lemma bsim_6404_00 : halts (TM_from_str "1RB1LG_0RC0RB_1RD0RA_0LE---_1LG0RF_1LD1LA_0LA0LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 120002358). vm_cast_no_check (eq_refl (Some true)). Qed.
