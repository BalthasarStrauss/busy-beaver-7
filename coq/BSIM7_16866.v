(* BSIM7_16866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36607826651 ops=23227628 p=12 *)
Lemma bsim_16866_00 : halts (TM_from_str "1RB0LC_1LC0RE_1LE1RD_0RC1LE_0LG1RF_---1LA_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
