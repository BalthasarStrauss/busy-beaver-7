(* BSIM7_15039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34019428420280 ops=22357014 p=12 *)
Lemma bsim_15039_00 : halts (TM_from_str "1RB0LB_0LC1RD_---1LD_1LE0RG_0LF0RB_1LA1LE_1LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22357030). vm_cast_no_check (eq_refl (Some true)). Qed.
