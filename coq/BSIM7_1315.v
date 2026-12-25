(* BSIM7_1315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25095065679138 ops=22218687 p=12 *)
Lemma bsim_1315_00 : halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_1LB0LD_1RF0RB_0RD0RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22218703). vm_cast_no_check (eq_refl (Some true)). Qed.
