(* BSIM7_8693.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8693) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=303423573582 ops=40370730 p=4 *)
Lemma bsim_8693_00 : halts (TM_from_str "1RB0LE_1RC0RF_0RD0RA_1RE1RA_1LA0LC_1RC0RG_0RB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 40370746). vm_cast_no_check (eq_refl (Some true)). Qed.
