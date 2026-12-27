(* BSIM7_9224.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78225029856949 ops=41495772 p=12 *)
Lemma bsim_9224_00 : halts (TM_from_str "1RB0LF_1LC0LB_0RD1RC_1LE0RE_0LA1RG_1RA0LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41495788). vm_cast_no_check (eq_refl (Some true)). Qed.
