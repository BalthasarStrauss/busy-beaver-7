(* BSIM7_6799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18527936092 ops=210270216 p=12 *)
Lemma bsim_6799_00 : halts (TM_from_str "1RB0RF_1LC1RA_1RF0LD_1RE0LB_0RC0RG_1RB1RD_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 210270232). vm_cast_no_check (eq_refl (Some true)). Qed.
