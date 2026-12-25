(* BSIM7_1043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=443817671035 ops=86333648 p=12 *)
Lemma bsim_1043_00 : halts (TM_from_str "1RB0LC_1LC0RG_1RB1LD_0RE0RA_1LF0LD_1LA1RF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86333664). vm_cast_no_check (eq_refl (Some true)). Qed.
