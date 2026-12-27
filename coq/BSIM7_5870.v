(* BSIM7_5870.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89139847954383 ops=36705188 p=10 *)
Lemma bsim_5870_00 : halts (TM_from_str "1RB---_1LC1RF_0LD1LB_1LE0LB_1RC0LA_1RG0RF_0RC1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36705204). vm_cast_no_check (eq_refl (Some true)). Qed.
