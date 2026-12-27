(* BSIM7_4023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33211372251249 ops=21755175 p=12 *)
Lemma bsim_4023_00 : halts (TM_from_str "1RB0LG_1LC0RF_1LE0RD_1RC1LB_1LA0LC_0LB1RD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21755191). vm_cast_no_check (eq_refl (Some true)). Qed.
