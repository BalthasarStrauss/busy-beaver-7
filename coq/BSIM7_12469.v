(* BSIM7_12469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49151810531551 ops=25588948 p=7 *)
Lemma bsim_12469_00 : halts (TM_from_str "1RB0LC_0RC0RF_1LD1RE_0LA0LD_1RA---_1RG1LF_0LG0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25588964). vm_cast_no_check (eq_refl (Some true)). Qed.
