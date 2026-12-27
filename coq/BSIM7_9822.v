(* BSIM7_9822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71318948817042 ops=43060429 p=7 *)
Lemma bsim_9822_00 : halts (TM_from_str "1RB---_0LC1LB_0LG0LD_1LE0LF_1RE1LF_1LA0RF_0LE1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 43060445). vm_cast_no_check (eq_refl (Some true)). Qed.
