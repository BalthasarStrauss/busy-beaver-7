(* BSIM7_5724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824193 ops=88783930 p=9 *)
Lemma bsim_5724_00 : halts (TM_from_str "1RB0LG_1LC0RE_---1RD_1LA1LD_0RB0RF_1LA1RF_1RG1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
