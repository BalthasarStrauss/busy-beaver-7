(* BSIM7_3320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175922103726621 ops=36176165 p=12 *)
Lemma bsim_3320_00 : halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1RD1LE_0RB0LD_1LG1RA_1LB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36176181). vm_cast_no_check (eq_refl (Some true)). Qed.
