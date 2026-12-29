(* BSIM7_3181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=2275743016 ops=26484233 p=12 *)
Lemma bsim_3181_00 : ~ halts (TM_from_str "1RB1LB_1RC0RD_0LD1RB_0RA1RE_1LF1RG_1LC0LF_0LE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 26484249). vm_cast_no_check (eq_refl (Some false)). Qed.
