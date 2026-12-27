(* BSIM7_1933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84703419360289 ops=27961589 p=12 *)
Lemma bsim_1933_00 : halts (TM_from_str "1RB1LD_0RC---_1LD1RE_1LE1LF_1RA1RC_1RG0LF_0RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27961605). vm_cast_no_check (eq_refl (Some true)). Qed.
