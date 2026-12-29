(* BSIM7_11842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773943586314 ops=29471585 p=12 *)
Lemma bsim_11842_00 : halts (TM_from_str "1RB0LE_1LC0RG_1LD0LC_0RA0LC_1RF---_0RA0RE_0LG1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471601). vm_cast_no_check (eq_refl (Some true)). Qed.
