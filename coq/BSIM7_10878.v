(* BSIM7_10878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117748731590487 ops=45839206 p=12 *)
Lemma bsim_10878_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA1LD_1RF0LC_0RD0RG_1LD0RA_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45839222). vm_cast_no_check (eq_refl (Some true)). Qed.
