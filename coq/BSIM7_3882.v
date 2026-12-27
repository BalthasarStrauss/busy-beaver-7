(* BSIM7_3882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=77530413185 ops=34658049 p=12 *)
Lemma bsim_3882_00 : ~ halts (TM_from_str "1RB1LB_1LC1RG_1RA1RD_0RE0RD_1LF0LF_1LE1LC_---1RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 34658065). vm_cast_no_check (eq_refl (Some false)). Qed.
