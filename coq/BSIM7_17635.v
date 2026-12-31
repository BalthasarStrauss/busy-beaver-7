(* BSIM7_17635.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17635) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87961093811634 ops=21561524 p=12 *)
Lemma bsim_17635_00 : halts (TM_from_str "1RB0LE_1RC1RF_1RD1RG_0LE---_1LB1LA_1LG0RE_0RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21561540). vm_cast_no_check (eq_refl (Some true)). Qed.
