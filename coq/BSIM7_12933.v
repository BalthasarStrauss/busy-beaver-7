(* BSIM7_12933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=196711237009710 ops=41476949 p=10 *)
Lemma bsim_12933_00 : halts (TM_from_str "1RB0RF_0RC0LE_0LD1LA_1LE1LF_1LG0RA_1LC---_0LA0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41476965). vm_cast_no_check (eq_refl (Some true)). Qed.
