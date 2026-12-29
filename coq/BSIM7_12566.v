(* BSIM7_12566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91292074358644 ops=39044491 p=12 *)
Lemma bsim_12566_00 : halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE1LD_0RF0LD_1RA0RG_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39044507). vm_cast_no_check (eq_refl (Some true)). Qed.
