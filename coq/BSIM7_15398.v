(* BSIM7_15398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52776679781229 ops=22730682 p=10 *)
Lemma bsim_15398_00 : halts (TM_from_str "1RB0LF_1RC0RA_0LC1RD_1RE---_1LA0RF_0RG0LA_0LE0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730698). vm_cast_no_check (eq_refl (Some true)). Qed.
