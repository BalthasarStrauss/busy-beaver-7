(* BSIM7_13973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=2962408074489 ops=22270449 p=12 *)
Lemma bsim_13973_00 : ~ halts (TM_from_str "1RB0RA_1LC1LG_0LD0LC_1RD0RE_1LF0RF_0LB---_1LC1RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 22270465). vm_cast_no_check (eq_refl (Some false)). Qed.
