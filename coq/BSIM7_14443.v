(* BSIM7_14443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913940987411 ops=23060615 p=12 *)
Lemma bsim_14443_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LG1LE_0LC0LG_---1RE_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23060631). vm_cast_no_check (eq_refl (Some true)). Qed.
