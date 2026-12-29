(* BSIM7_4030.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4030) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=777247638 ops=40477724 p=6 *)
Lemma bsim_4030_00 : ~ halts (TM_from_str "1RB1RG_1RC0LB_1LD1RE_---1LB_1RF0RE_1RA0RC_0LA0LE") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 40477740). vm_cast_no_check (eq_refl (Some false)). Qed.
