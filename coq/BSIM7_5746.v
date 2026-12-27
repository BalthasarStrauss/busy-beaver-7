(* BSIM7_5746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50096736834070 ops=23445663 p=12 *)
Lemma bsim_5746_00 : halts (TM_from_str "1RB1RF_1RC1RG_1LD0RF_0LF0LE_1RC1LD_1RA0LC_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23445679). vm_cast_no_check (eq_refl (Some true)). Qed.
