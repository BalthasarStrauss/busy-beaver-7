(* BSIM7_2780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103159766980989 ops=34887917 p=12 *)
Lemma bsim_2780_00 : halts (TM_from_str "1RB1RF_1RC1LE_1LD1LD_0RA0LE_1RF0LB_0LF1RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34887933). vm_cast_no_check (eq_refl (Some true)). Qed.
