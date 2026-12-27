(* BSIM7_6573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081233839771 ops=31533817 p=12 *)
Lemma bsim_6573_00 : halts (TM_from_str "1RB0RA_0RC1RF_0LD0LG_1LE1RG_1RA1LC_---1LA_1LG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31533833). vm_cast_no_check (eq_refl (Some true)). Qed.
