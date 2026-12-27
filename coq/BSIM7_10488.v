(* BSIM7_10488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29295795209 ops=44700735 p=6 *)
Lemma bsim_10488_00 : halts (TM_from_str "1RB0LG_1RC0LD_1LB0RF_1RB0LE_1RA1LF_0LA0RB_---1RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44700751). vm_cast_no_check (eq_refl (Some true)). Qed.
