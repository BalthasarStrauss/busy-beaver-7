(* BSIM7_12881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193907383468824 ops=34423365 p=12 *)
Lemma bsim_12881_00 : halts (TM_from_str "1RB0LA_0RC1RG_1RD1RE_1LA0LF_1LD0RA_1RD0LD_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34423381). vm_cast_no_check (eq_refl (Some true)). Qed.
