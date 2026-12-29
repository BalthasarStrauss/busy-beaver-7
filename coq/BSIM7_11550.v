(* BSIM7_11550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=13527348722511 ops=29194090 p=12 *)
Lemma bsim_11550_00 : ~ halts (TM_from_str "1RB0RA_1LC0RA_0LF1RD_0LC1LE_---0RF_1LA0LG_1LB1LD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 29194106). vm_cast_no_check (eq_refl (Some false)). Qed.
