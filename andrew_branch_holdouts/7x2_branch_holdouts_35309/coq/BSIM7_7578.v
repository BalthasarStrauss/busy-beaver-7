(* BSIM7_7578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11534031090 ops=394789811 p=10 *)
Lemma bsim_7578_00 : halts (TM_from_str "1RB0RG_0RC0LE_1RD0RF_0LE1RC_0LF1LD_0RA1LE_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 394789827). vm_cast_no_check (eq_refl (Some true)). Qed.
