(* BSIM7_13590.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127209575877 ops=21172069 p=9 *)
Lemma bsim_13590_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RB_0LE1RE_0LF0RF_0LC1RG_0RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21172085). vm_cast_no_check (eq_refl (Some true)). Qed.
