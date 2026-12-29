(* BSIM7_3817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37414557270 ops=32458042 p=12 *)
Lemma bsim_3817_00 : halts (TM_from_str "1RB---_1LB0LC_1RD1LC_1LE1RF_1LB1RE_1RG0RE_0LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32458058). vm_cast_no_check (eq_refl (Some true)). Qed.
