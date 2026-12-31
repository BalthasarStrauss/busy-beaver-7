(* BSIM7_17633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10483198737100 ops=21471867 p=12 *)
Lemma bsim_17633_00 : halts (TM_from_str "1RB0RG_1RC0RE_1LD0LC_0RE0LC_1RF1LE_0RA1RD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21471883). vm_cast_no_check (eq_refl (Some true)). Qed.
