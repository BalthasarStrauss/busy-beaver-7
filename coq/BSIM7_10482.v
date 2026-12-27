(* BSIM7_10482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29295961909 ops=44700735 p=6 *)
Lemma bsim_10482_00 : halts (TM_from_str "1RB0LD_1RC0LA_1LB0RF_1RE1LF_1RB1LG_0LE0RB_---1RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44700751). vm_cast_no_check (eq_refl (Some true)). Qed.
