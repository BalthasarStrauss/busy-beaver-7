(* BSIM7_1066.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1066) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131912791265 ops=98200607 p=12 *)
Lemma bsim_1066_00 : halts (TM_from_str "1RB---_1RC0RD_1LD1LC_1RF0LE_1RA0LC_1RE0RG_0LF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 98200623). vm_cast_no_check (eq_refl (Some true)). Qed.
