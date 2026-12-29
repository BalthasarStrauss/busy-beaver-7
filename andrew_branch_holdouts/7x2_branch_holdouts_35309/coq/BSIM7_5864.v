(* BSIM7_5864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060084108 ops=88783930 p=9 *)
Lemma bsim_5864_00 : halts (TM_from_str "1RB1LD_1LC1LA_1RB1LC_1RE0LC_---0RF_0RE0RG_1LD1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
