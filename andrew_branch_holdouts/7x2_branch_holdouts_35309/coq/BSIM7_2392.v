(* BSIM7_2392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=703097609 ops=15470901 p=10 *)
Lemma bsim_2392_00 : ~ halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LG---_0RF1RD") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 15470917). vm_cast_no_check (eq_refl (Some false)). Qed.
