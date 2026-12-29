(* BSIM7_12425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58380613345888 ops=20629592 p=12 *)
Lemma bsim_12425_00 : halts (TM_from_str "1RB1LC_0LA---_1LD1RF_1RE1LE_1RC0LE_1RA0RG_1LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20629608). vm_cast_no_check (eq_refl (Some true)). Qed.
