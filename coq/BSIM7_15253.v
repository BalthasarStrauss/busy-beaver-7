(* BSIM7_15253.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93333578624433 ops=26301771 p=12 *)
Lemma bsim_15253_00 : halts (TM_from_str "1RB0RE_1RC0LD_1LB1RF_0LE0LB_0RA1RE_1RG---_1LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26301787). vm_cast_no_check (eq_refl (Some true)). Qed.
