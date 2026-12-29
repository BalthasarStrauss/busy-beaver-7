(* BSIM7_12455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60317715946312 ops=23166749 p=12 *)
Lemma bsim_12455_00 : halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0LC1LG_1RA1RB_1RC0LC_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23166765). vm_cast_no_check (eq_refl (Some true)). Qed.
