(* BSIM7_4124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98778206532554 ops=34506882 p=12 *)
Lemma bsim_4124_00 : halts (TM_from_str "1RB0LF_1RC0RD_1RD1LD_1LE1RE_1RG0RA_1LA1LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34506898). vm_cast_no_check (eq_refl (Some true)). Qed.
