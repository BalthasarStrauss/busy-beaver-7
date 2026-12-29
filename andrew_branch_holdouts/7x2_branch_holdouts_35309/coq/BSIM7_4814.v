(* BSIM7_4814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=799561803 ops=29054232 p=12 *)
Lemma bsim_4814_00 : ~ halts (TM_from_str "1RB0RB_0LC0RA_1LE1LD_1LE1LG_0LF1LE_1LA1LC_0RD---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 29054248). vm_cast_no_check (eq_refl (Some false)). Qed.
