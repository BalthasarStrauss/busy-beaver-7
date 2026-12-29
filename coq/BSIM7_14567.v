(* BSIM7_14567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=44572523529 ops=20045182 p=12 *)
Lemma bsim_14567_00 : ~ halts (TM_from_str "1RB0LG_0LC1RF_0LF1RD_1LE0RE_1RF1LA_1RA1LC_---0LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20045198). vm_cast_no_check (eq_refl (Some false)). Qed.
