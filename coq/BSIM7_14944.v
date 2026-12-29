(* BSIM7_14944.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14944) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468393365277 ops=22056722 p=12 *)
Lemma bsim_14944_00 : halts (TM_from_str "1RB0LD_1LC0RE_0RE1LD_0LC0LD_1RE0RF_0RG1RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22056738). vm_cast_no_check (eq_refl (Some true)). Qed.
