(* BSIM7_7711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66703432894299 ops=28661172 p=12 *)
Lemma bsim_7711_00 : halts (TM_from_str "1RB1LF_1LC0LE_1RB0RD_1RA1LB_0LA1LD_---1RG_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28661188). vm_cast_no_check (eq_refl (Some true)). Qed.
