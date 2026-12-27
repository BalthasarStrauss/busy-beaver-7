(* BSIM7_5749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35465293924123 ops=23555717 p=12 *)
Lemma bsim_5749_00 : halts (TM_from_str "1RB---_0RC0RD_1LA0LG_1LE1RB_1RF1LC_1RC1RD_1RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23555733). vm_cast_no_check (eq_refl (Some true)). Qed.
