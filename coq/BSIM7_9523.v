(* BSIM7_9523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169286682953470 ops=42626953 p=12 *)
Lemma bsim_9523_00 : halts (TM_from_str "1RB1RF_1LC0RG_1RD1LB_0RA1LE_0LB0LC_1LD0RF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42626969). vm_cast_no_check (eq_refl (Some true)). Qed.
