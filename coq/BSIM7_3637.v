(* BSIM7_3637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95041756686 ops=39960383 p=12 *)
Lemma bsim_3637_00 : halts (TM_from_str "1RB0RF_1RC---_1LD0RE_1LA1LC_1RG1LF_0LE1RC_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39960399). vm_cast_no_check (eq_refl (Some true)). Qed.
