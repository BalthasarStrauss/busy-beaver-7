(* BSIM7_7901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51351014502 ops=827584848 p=12 *)
Lemma bsim_7901_00 : halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1RA0LE_0LD0RF_0LB0RD_0RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 827584864). vm_cast_no_check (eq_refl (Some true)). Qed.
