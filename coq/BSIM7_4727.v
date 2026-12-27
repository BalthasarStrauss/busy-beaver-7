(* BSIM7_4727.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28079776066178 ops=34070814 p=12 *)
Lemma bsim_4727_00 : halts (TM_from_str "1RB0LB_1LC0RG_---1LD_1LE0LD_0RF1LF_1LA1RD_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34070830). vm_cast_no_check (eq_refl (Some true)). Qed.
