(* BSIM7_2380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15824964679 ops=14894890 p=12 *)
Lemma bsim_2380_00 : halts (TM_from_str "1RB---_1LC1LG_1LE1LD_0LB0RG_1RF0LA_1RC1RF_1LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 14894906). vm_cast_no_check (eq_refl (Some true)). Qed.
