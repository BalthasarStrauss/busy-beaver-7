(* BSIM7_10618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173204593806985 ops=30320076 p=12 *)
Lemma bsim_10618_00 : halts (TM_from_str "1RB1LB_0LC---_0LD1RD_1LE0RD_0RC0LF_1LG1LE_1RD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30320092). vm_cast_no_check (eq_refl (Some true)). Qed.
