(* BSIM7_14958.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36602029333 ops=23227628 p=12 *)
Lemma bsim_14958_00 : halts (TM_from_str "1RB0LC_1LC0RE_1LE1RD_0RC1LE_0LG1RF_---1LA_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
