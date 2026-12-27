(* BSIM7_7699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57952790443007 ops=28229155 p=12 *)
Lemma bsim_7699_00 : halts (TM_from_str "1RB1RC_0LA1RG_0LD---_0RE1RD_1LF0RD_0LG0LF_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28229171). vm_cast_no_check (eq_refl (Some true)). Qed.
