(* BSIM7_17921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3847190201131 ops=22751836 p=4 *)
Lemma bsim_17921_00 : halts (TM_from_str "1RB1RF_1LC1RD_---1LD_1LA0RE_1RA1RF_0RG0LF_1RB0RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 22751852). vm_cast_no_check (eq_refl (Some true)). Qed.
