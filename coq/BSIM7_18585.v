(* BSIM7_18585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11728136615784 ops=23666355 p=12 *)
Lemma bsim_18585_00 : halts (TM_from_str "1RB1RB_1RC0RB_1LD1RB_1LE1RD_0LF0LD_1LG0LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23666371). vm_cast_no_check (eq_refl (Some true)). Qed.
