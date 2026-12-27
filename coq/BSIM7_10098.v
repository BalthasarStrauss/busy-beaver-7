(* BSIM7_10098.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10098) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30909646461875 ops=25882771 p=12 *)
Lemma bsim_10098_00 : halts (TM_from_str "1RB---_1LC0LE_0LF0LD_1RE0RD_1LB1LG_1LD0LA_0LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25882787). vm_cast_no_check (eq_refl (Some true)). Qed.
