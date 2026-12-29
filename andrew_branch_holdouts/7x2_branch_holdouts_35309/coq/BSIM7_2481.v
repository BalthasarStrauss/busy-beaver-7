(* BSIM7_2481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906547493515 ops=17141418 p=12 *)
Lemma bsim_2481_00 : halts (TM_from_str "1RB0LE_1LC1RF_0LD0LC_1RE1RG_1RF0RG_0RA0RE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141434). vm_cast_no_check (eq_refl (Some true)). Qed.
