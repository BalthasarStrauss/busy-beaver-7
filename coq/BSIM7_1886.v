(* BSIM7_1886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41319080839 ops=27251809 p=12 *)
Lemma bsim_1886_00 : halts (TM_from_str "1RB0RD_1RC0RE_1LA1RG_0RE1RE_1LE0LF_1RA1LF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27251825). vm_cast_no_check (eq_refl (Some true)). Qed.
