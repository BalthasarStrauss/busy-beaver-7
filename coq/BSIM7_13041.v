(* BSIM7_13041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65661094608 ops=31313847 p=12 *)
Lemma bsim_13041_00 : halts (TM_from_str "1RB1RG_1LC1RD_0RD1LB_1RB0RE_---0LF_1LA1RG_0RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31313863). vm_cast_no_check (eq_refl (Some true)). Qed.
