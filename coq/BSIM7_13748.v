(* BSIM7_13748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112851340762860 ops=20745022 p=8 *)
Lemma bsim_13748_00 : halts (TM_from_str "1RB1LG_1RC0LF_1LD0RG_0LE1LD_1RA0LC_---1RE_1RA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20745038). vm_cast_no_check (eq_refl (Some true)). Qed.
