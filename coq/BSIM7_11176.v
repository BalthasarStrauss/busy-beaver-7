(* BSIM7_11176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169684783491268 ops=46536289 p=12 *)
Lemma bsim_11176_00 : halts (TM_from_str "1RB0RA_1LC0RF_0LE0RD_1RA1LB_1LD0LG_---0RA_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46536305). vm_cast_no_check (eq_refl (Some true)). Qed.
