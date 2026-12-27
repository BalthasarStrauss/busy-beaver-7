(* BSIM7_6986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61864274587 ops=27905644 p=12 *)
Lemma bsim_6986_00 : halts (TM_from_str "1RB0RC_1LC1RA_1RD1LD_0LE1LF_0RF1LA_1RG1LD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27905660). vm_cast_no_check (eq_refl (Some true)). Qed.
