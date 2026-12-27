(* BSIM7_4530.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14535460618861 ops=22135642 p=9 *)
Lemma bsim_4530_00 : halts (TM_from_str "1RB1RG_1RC0LC_1LD1RF_---0LE_1LB0LE_0RA0RE_1LG0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135658). vm_cast_no_check (eq_refl (Some true)). Qed.
