(* BSIM7_10489.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10489) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34164449119 ops=44700735 p=6 *)
Lemma bsim_10489_00 : halts (TM_from_str "1RB1LG_1RC0LD_1LB0RF_0RF0LE_1RA1LF_0LA0RB_---0RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44700751). vm_cast_no_check (eq_refl (Some true)). Qed.
