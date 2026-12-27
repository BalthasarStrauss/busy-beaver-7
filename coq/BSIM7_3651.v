(* BSIM7_3651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27429222764134 ops=20295584 p=12 *)
Lemma bsim_3651_00 : halts (TM_from_str "1RB1RD_0LC1RF_0RD1LB_1RE0RE_0RA0LA_1RG1LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20295600). vm_cast_no_check (eq_refl (Some true)). Qed.
