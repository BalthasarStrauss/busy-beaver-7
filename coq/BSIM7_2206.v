(* BSIM7_2206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84061458698 ops=31033379 p=12 *)
Lemma bsim_2206_00 : halts (TM_from_str "1RB0RB_1LC1RE_0LB1LD_0RB---_0RG1LF_1LE1LG_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033395). vm_cast_no_check (eq_refl (Some true)). Qed.
