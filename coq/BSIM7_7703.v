(* BSIM7_7703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55864634075 ops=28326246 p=12 *)
Lemma bsim_7703_00 : halts (TM_from_str "1RB1LF_0RC1LF_1RD0RA_1LE0LG_0RF1LD_0LA1RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28326262). vm_cast_no_check (eq_refl (Some true)). Qed.
