(* BSIM7_7971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36433024999313 ops=35097305 p=12 *)
Lemma bsim_7971_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LD1RE_0RF0LC_0LD---_1RG1LF_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35097321). vm_cast_no_check (eq_refl (Some true)). Qed.
