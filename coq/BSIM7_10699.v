(* BSIM7_10699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108001484318 ops=44842169 p=12 *)
Lemma bsim_10699_00 : halts (TM_from_str "1RB0RF_1LC1RD_0LF1LD_1RE1LF_---0RC_1RA1LG_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44842185). vm_cast_no_check (eq_refl (Some true)). Qed.
