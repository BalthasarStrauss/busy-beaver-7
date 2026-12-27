(* BSIM7_4144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=29564433402588 ops=20068561 p=12 *)
Lemma bsim_4144_00 : ~ halts (TM_from_str "1RB1RA_1RC0RC_1RD0RA_1LE0LF_---0LD_1RG0LG_1RG0LA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20068577). vm_cast_no_check (eq_refl (Some false)). Qed.
