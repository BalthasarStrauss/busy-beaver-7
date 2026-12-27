(* BSIM7_5724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39931911621 ops=21211787 p=12 *)
Lemma bsim_5724_00 : halts (TM_from_str "1RB---_0RC1LD_1LA1RG_1LB1LE_0LD1RF_1RC1LC_0RE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211803). vm_cast_no_check (eq_refl (Some true)). Qed.
