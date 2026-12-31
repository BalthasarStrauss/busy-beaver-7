(* BSIM7_17561.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=219604914030 ops=23972583 p=8 *)
Lemma bsim_17561_00 : halts (TM_from_str "1RB0RG_1RC0RE_1LD0RE_0LE0LC_1RF0LC_1RA0RB_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23972599). vm_cast_no_check (eq_refl (Some true)). Qed.
