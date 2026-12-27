(* BSIM7_11464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72652699888323 ops=47455873 p=12 *)
Lemma bsim_11464_00 : halts (TM_from_str "1RB0LD_1RC0RD_1LA1RF_1LC0RE_1RD0RA_---0RG_1LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47455889). vm_cast_no_check (eq_refl (Some true)). Qed.
