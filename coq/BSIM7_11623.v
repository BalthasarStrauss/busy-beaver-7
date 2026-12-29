(* BSIM7_11623.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39383457095511 ops=41141502 p=12 *)
Lemma bsim_11623_00 : halts (TM_from_str "1RB1RG_1LC0LA_---0LD_0LE0LD_1LF1LB_1RA0RE_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41141518). vm_cast_no_check (eq_refl (Some true)). Qed.
