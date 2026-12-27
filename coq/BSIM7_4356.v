(* BSIM7_4356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11950905630 ops=32343947 p=12 *)
Lemma bsim_4356_00 : halts (TM_from_str "1RB0LB_1RC---_1RD0LD_0RE0LE_1LF1RG_0LC1LF_1LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32343963). vm_cast_no_check (eq_refl (Some true)). Qed.
