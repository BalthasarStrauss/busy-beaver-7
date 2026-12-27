(* BSIM7_2788.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171869014465357 ops=34966434 p=12 *)
Lemma bsim_2788_00 : halts (TM_from_str "1RB1LC_1LC0RF_0LE1LD_1RE1LG_0LA0RB_1LD0RF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34966450). vm_cast_no_check (eq_refl (Some true)). Qed.
