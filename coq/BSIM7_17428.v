(* BSIM7_17428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11268617223521 ops=24407321 p=12 *)
Lemma bsim_17428_00 : halts (TM_from_str "1RB1RG_1RC1RD_1LB0RD_0RF1LE_0LD0LE_1RA1LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24407337). vm_cast_no_check (eq_refl (Some true)). Qed.
