(* BSIM7_15834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47945385282990 ops=27582564 p=10 *)
Lemma bsim_15834_00 : halts (TM_from_str "1RB0LF_1RC1RA_1RD---_1LE1LD_1RB0LD_1LA1RG_0RF1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27582580). vm_cast_no_check (eq_refl (Some true)). Qed.
