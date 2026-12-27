(* BSIM7_10026.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10026) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203143836253695 ops=43740792 p=12 *)
Lemma bsim_10026_00 : halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_1RD1LE_0RG1LF_0LA0LE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
