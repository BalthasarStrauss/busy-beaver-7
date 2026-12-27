(* BSIM7_6976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54169385184 ops=26164529 p=12 *)
Lemma bsim_6976_00 : halts (TM_from_str "1RB1RE_1LC1RF_1RD1LB_---0RA_1RC1RA_1LG0LD_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164545). vm_cast_no_check (eq_refl (Some true)). Qed.
