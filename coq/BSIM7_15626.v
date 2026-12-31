(* BSIM7_15626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18326974206093 ops=26896539 p=12 *)
Lemma bsim_15626_00 : halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE0LB_1LF1LB_1RG0LE_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26896555). vm_cast_no_check (eq_refl (Some true)). Qed.
