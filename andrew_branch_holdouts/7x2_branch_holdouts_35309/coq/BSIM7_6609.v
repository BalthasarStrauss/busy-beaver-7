(* BSIM7_6609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12109032521 ops=135381613 p=12 *)
Lemma bsim_6609_00 : halts (TM_from_str "1RB0LC_1LA1RD_0LB1LD_1LE1RF_0LG0RF_1LG0RE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 135381629). vm_cast_no_check (eq_refl (Some true)). Qed.
