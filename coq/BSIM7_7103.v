(* BSIM7_7103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108122170682 ops=22478878 p=12 *)
Lemma bsim_7103_00 : halts (TM_from_str "1RB0RF_1LC1RD_1RE1LD_0LC1LF_0RA1RB_1RG0LC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478894). vm_cast_no_check (eq_refl (Some true)). Qed.
