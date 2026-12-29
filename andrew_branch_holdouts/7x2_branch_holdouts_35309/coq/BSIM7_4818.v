(* BSIM7_4818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1371505263 ops=36518106 p=10 *)
Lemma bsim_4818_00 : ~ halts (TM_from_str "1RB0RB_1LC1RA_1LA1RD_1LE0LC_0LF0LD_0RC1LG_---1RF") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 36518122). vm_cast_no_check (eq_refl (Some false)). Qed.
