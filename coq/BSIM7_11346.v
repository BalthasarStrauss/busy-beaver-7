(* BSIM7_11346.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136211048474553 ops=46979595 p=12 *)
Lemma bsim_11346_00 : halts (TM_from_str "1RB1LD_1LC1RF_1LD0LC_1RE0RE_0RG0LB_1RD---_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46979611). vm_cast_no_check (eq_refl (Some true)). Qed.
