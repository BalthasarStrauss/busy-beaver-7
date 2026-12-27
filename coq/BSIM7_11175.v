(* BSIM7_11175.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165850828789254 ops=46535941 p=10 *)
Lemma bsim_11175_00 : halts (TM_from_str "1RB0RE_1RC1RA_1RD0RB_0LE1LD_1LA1LF_0LG1LD_---1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46535957). vm_cast_no_check (eq_refl (Some true)). Qed.
