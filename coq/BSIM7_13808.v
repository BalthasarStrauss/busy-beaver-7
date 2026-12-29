(* BSIM7_13808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26386396218489 ops=22134838 p=12 *)
Lemma bsim_13808_00 : halts (TM_from_str "1RB0RE_0RC0LF_1LD0RB_1LA0LD_0RG0LC_1RF1RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22134854). vm_cast_no_check (eq_refl (Some true)). Qed.
