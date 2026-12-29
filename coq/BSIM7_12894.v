(* BSIM7_12894.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43504872806045 ops=36125960 p=10 *)
Lemma bsim_12894_00 : halts (TM_from_str "1RB0LC_1LC0RG_0LD0LB_1RE1RF_1RF0RG_0RA0RE_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36125976). vm_cast_no_check (eq_refl (Some true)). Qed.
