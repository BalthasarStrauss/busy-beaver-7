(* BSIM7_14597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102370787958 ops=23619544 p=12 *)
Lemma bsim_14597_00 : halts (TM_from_str "1RB0RC_1LC0LD_1RD1LD_0LE1RF_1LC1LA_1RA0RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23619560). vm_cast_no_check (eq_refl (Some true)). Qed.
