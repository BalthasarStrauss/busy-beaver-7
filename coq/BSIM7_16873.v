(* BSIM7_16873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48783380309 ops=23227628 p=12 *)
Lemma bsim_16873_00 : halts (TM_from_str "1RB1RC_1LA0RF_0RE1LD_1RA0LE_1LF1RC_0LD1RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
