(* BSIM7_2032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=10145619651107 ops=29194090 p=12 *)
Lemma bsim_2032_00 : ~ halts (TM_from_str "1RB0RA_1LC0RA_0LF1RD_0LC0LE_---1LB_1LA0LG_1RB1LD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 29194106). vm_cast_no_check (eq_refl (Some false)). Qed.
