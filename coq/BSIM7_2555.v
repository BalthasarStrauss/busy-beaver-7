(* BSIM7_2555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57675083603371 ops=23539860 p=4 *)
Lemma bsim_2555_00 : halts (TM_from_str "1RB1LC_1RC0LE_1RD0RF_1LE1RG_1RB1LB_1RA0LD_1LA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23539876). vm_cast_no_check (eq_refl (Some true)). Qed.
