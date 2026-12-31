(* BSIM7_17803.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17803) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7825965576898 ops=21713443 p=12 *)
Lemma bsim_17803_00 : halts (TM_from_str "1RB1LG_0LC0LA_---1LD_1RE0LA_1RF0RD_1LD1RE_0LB0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21713459). vm_cast_no_check (eq_refl (Some true)). Qed.
