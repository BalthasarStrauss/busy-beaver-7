(* BSIM7_5223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72542850131 ops=24048399 p=10 *)
Lemma bsim_5223_00 : halts (TM_from_str "1RB1LA_1LB0LC_0RD0LF_0RE---_0RB0LF_1RD1LG_1LD0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24048415). vm_cast_no_check (eq_refl (Some true)). Qed.
