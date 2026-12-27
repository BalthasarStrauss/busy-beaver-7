(* BSIM7_3111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110182811727727 ops=37329633 p=12 *)
Lemma bsim_3111_00 : halts (TM_from_str "1RB---_0RC0RG_1LD0LC_1RE0LC_1RF0RD_1LD0LG_0RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37329649). vm_cast_no_check (eq_refl (Some true)). Qed.
