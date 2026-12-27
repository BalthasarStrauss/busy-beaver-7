(* BSIM7_9938.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85337802164 ops=43447690 p=12 *)
Lemma bsim_9938_00 : halts (TM_from_str "1RB1RG_0LC1RF_0RE1LD_1LC1LG_---1LF_1LA0RA_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43447706). vm_cast_no_check (eq_refl (Some true)). Qed.
