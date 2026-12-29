(* BSIM7_6229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11724494273 ops=105415177 p=11 *)
Lemma bsim_6229_00 : halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_1RG---_0RC1LF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 105415193). vm_cast_no_check (eq_refl (Some true)). Qed.
