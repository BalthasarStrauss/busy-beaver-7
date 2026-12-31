(* BSIM7_17006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19563134711562 ops=23417355 p=12 *)
Lemma bsim_17006_00 : halts (TM_from_str "1RB---_0LC0LD_1RE1LA_1RF1LE_1LB1LD_0RG0RF_1LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23417371). vm_cast_no_check (eq_refl (Some true)). Qed.
