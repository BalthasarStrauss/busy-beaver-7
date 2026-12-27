(* BSIM7_9291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4798939465701 ops=41701289 p=8 *)
Lemma bsim_9291_00 : halts (TM_from_str "1RB0RD_1RC0RF_1RD---_0LE0RB_0LB1LE_1RG0LD_1RA1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41701305). vm_cast_no_check (eq_refl (Some true)). Qed.
