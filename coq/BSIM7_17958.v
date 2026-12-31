(* BSIM7_17958.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37488082941575 ops=23447447 p=12 *)
Lemma bsim_17958_00 : halts (TM_from_str "1RB0LE_0RC0RB_1RD1RB_1LA0LF_1RF---_1LG1LF_0LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23447463). vm_cast_no_check (eq_refl (Some true)). Qed.
