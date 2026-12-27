(* BSIM7_7350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23236248126710 ops=20191619 p=12 *)
Lemma bsim_7350_00 : halts (TM_from_str "1RB0RE_0RC0LD_1LD1RA_1LB0LD_1RF0RE_1LB0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20191635). vm_cast_no_check (eq_refl (Some true)). Qed.
