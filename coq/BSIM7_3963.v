(* BSIM7_3963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17650036412 ops=28230526 p=8 *)
Lemma bsim_3963_00 : halts (TM_from_str "1RB---_0RC0LB_0RD1RF_1RE0LG_1RF0RA_1LD0LB_1LD0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28230542). vm_cast_no_check (eq_refl (Some true)). Qed.
