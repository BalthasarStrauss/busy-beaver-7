(* BSIM7_2790.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2790) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=32646120830536 ops=35008710 p=6 *)
Lemma bsim_2790_00 : ~ halts (TM_from_str "1RB0RG_0RC0LE_1LC1LD_0LE---_1LF1LC_1LG1LB_1RG0RA") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 35008726). vm_cast_no_check (eq_refl (Some false)). Qed.
