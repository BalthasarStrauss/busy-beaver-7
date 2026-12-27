(* BSIM7_1793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11852078108134 ops=26254626 p=12 *)
Lemma bsim_1793_00 : halts (TM_from_str "1RB0LC_0LC0RE_1LD0LD_1LA0RG_1RF0RD_1RB---_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26254642). vm_cast_no_check (eq_refl (Some true)). Qed.
