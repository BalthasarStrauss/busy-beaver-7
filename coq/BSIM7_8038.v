(* BSIM7_8038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74899912282 ops=27771086 p=9 *)
Lemma bsim_8038_00 : halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE0RB_1LB0LD_0RG1RA_0LD0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27771102). vm_cast_no_check (eq_refl (Some true)). Qed.
