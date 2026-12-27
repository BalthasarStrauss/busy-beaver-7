(* BSIM7_5743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=82096994045754 ops=22981566 p=10 *)
Lemma bsim_5743_00 : ~ halts (TM_from_str "1RB0LC_1LC1LD_1RD0LB_0RC0RE_1RF0RE_0RA0RG_0RB---") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 22981582). vm_cast_no_check (eq_refl (Some false)). Qed.
