(* BSIM7_7330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216842660203771 ops=20505244 p=12 *)
Lemma bsim_7330_00 : halts (TM_from_str "1RB0LD_0RC1RE_1LD1LE_1LA1LB_1RF0LD_---0RG_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505260). vm_cast_no_check (eq_refl (Some true)). Qed.
