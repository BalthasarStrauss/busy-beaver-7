(* BSIM7_18186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41058811061822 ops=21186946 p=12 *)
Lemma bsim_18186_00 : halts (TM_from_str "1RB1RD_1RC0LB_0RD1RA_1LE1RF_1LB1RG_1LF0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21186962). vm_cast_no_check (eq_refl (Some true)). Qed.
