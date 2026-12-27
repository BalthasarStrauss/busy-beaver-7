(* BSIM7_5637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65199450770360 ops=34694648 p=12 *)
Lemma bsim_5637_00 : halts (TM_from_str "1RB0RA_0LC1RA_0LD1RC_1RE1LD_1LG1LF_---0LE_1LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34694664). vm_cast_no_check (eq_refl (Some true)). Qed.
