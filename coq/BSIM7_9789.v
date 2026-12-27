(* BSIM7_9789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123120314891039 ops=42883459 p=7 *)
Lemma bsim_9789_00 : halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_0LE0LG_1RC0LB_0RC---_1LD1LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 42883475). vm_cast_no_check (eq_refl (Some true)). Qed.
