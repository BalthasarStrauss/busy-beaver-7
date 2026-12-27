(* BSIM7_10594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1295075896224 ops=27242777 p=8 *)
Lemma bsim_10594_00 : halts (TM_from_str "1RB---_0LC1RE_1LD0LC_0LE0LG_1RF1RA_0RG0RE_1LC0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27242793). vm_cast_no_check (eq_refl (Some true)). Qed.
