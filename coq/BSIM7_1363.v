(* BSIM7_1363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20731861398983 ops=22892830 p=12 *)
Lemma bsim_1363_00 : halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_0RA0LC_1RA1RF_1RG1RD_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22892846). vm_cast_no_check (eq_refl (Some true)). Qed.
