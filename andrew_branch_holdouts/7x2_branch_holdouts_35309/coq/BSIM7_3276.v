(* BSIM7_3276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26447782276 ops=28718733 p=9 *)
Lemma bsim_3276_00 : halts (TM_from_str "1RB0LE_0RC0RG_1LD---_1LA1RD_0RF1LE_1LC0LB_1RF0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28718749). vm_cast_no_check (eq_refl (Some true)). Qed.
