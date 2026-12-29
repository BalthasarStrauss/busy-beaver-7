(* BSIM7_4059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22633024222897 ops=42734614 p=12 *)
Lemma bsim_4059_00 : halts (TM_from_str "1RB---_1RC1LC_1RD0RG_1LE0LD_1RF0LD_0RC0LC_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42734630). vm_cast_no_check (eq_refl (Some true)). Qed.
