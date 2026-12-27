(* BSIM7_2741.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53650813765871 ops=29436693 p=12 *)
Lemma bsim_2741_00 : halts (TM_from_str "1RB1LG_0RC1LE_1LD0RF_0LB---_0LA0LE_0RB0RF_0LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29436709). vm_cast_no_check (eq_refl (Some true)). Qed.
