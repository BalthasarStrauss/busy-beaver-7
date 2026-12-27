(* BSIM7_10142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13682838004821 ops=32162965 p=7 *)
Lemma bsim_10142_00 : halts (TM_from_str "1RB1LF_0RC---_1LD0LC_1RE0LC_1RF0RE_1RG0RD_1LA0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 32162981). vm_cast_no_check (eq_refl (Some true)). Qed.
