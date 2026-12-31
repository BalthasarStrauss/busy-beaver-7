(* BSIM7_16829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40696721101551 ops=23060615 p=12 *)
Lemma bsim_16829_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1RD1LE_0LC1RG_---0RA_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23060631). vm_cast_no_check (eq_refl (Some true)). Qed.
