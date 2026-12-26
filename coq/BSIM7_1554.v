(* BSIM7_1554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39220160454 ops=22294174 p=12 *)
Lemma bsim_1554_00 : halts (TM_from_str "1RB0LF_1RC1RA_1LD1RE_0LA1LD_0RG0LA_1LE0RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22294190). vm_cast_no_check (eq_refl (Some true)). Qed.
