(* BSIM7_947.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59734357525 ops=54137360 p=12 *)
Lemma bsim_947_00 : halts (TM_from_str "1RB1LA_1RC0RD_0LD1RF_1LE1RD_1LE0LA_1RG0RA_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54137376). vm_cast_no_check (eq_refl (Some true)). Qed.
