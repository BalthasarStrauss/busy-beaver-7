(* BSIM7_4613.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103481903230 ops=33010928 p=12 *)
Lemma bsim_4613_00 : halts (TM_from_str "1RB0RE_1LC---_0RD1RC_0LD1RE_1LF1RA_1LG0LG_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33010944). vm_cast_no_check (eq_refl (Some true)). Qed.
