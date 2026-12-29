(* BSIM7_2332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=691991749 ops=14081480 p=12 *)
Lemma bsim_2332_00 : ~ halts (TM_from_str "1RB0LD_0RC0LC_1LD0RA_1LE1LF_0LA1LC_1LA1LG_0RF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 14081496). vm_cast_no_check (eq_refl (Some false)). Qed.
