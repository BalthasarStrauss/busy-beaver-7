(* BSIM7_3709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41118310569836 ops=26454673 p=12 *)
Lemma bsim_3709_00 : halts (TM_from_str "1RB0LF_0RC1RD_1LA1RA_0RE1RG_1RC0RB_0RG0LF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26454689). vm_cast_no_check (eq_refl (Some true)). Qed.
