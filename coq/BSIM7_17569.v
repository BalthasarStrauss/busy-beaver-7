(* BSIM7_17569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23607622632524 ops=24776923 p=12 *)
Lemma bsim_17569_00 : halts (TM_from_str "1RB0RE_1RC1LG_0LD0RF_0LE1LD_1RF0LD_1RA1LB_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24776939). vm_cast_no_check (eq_refl (Some true)). Qed.
