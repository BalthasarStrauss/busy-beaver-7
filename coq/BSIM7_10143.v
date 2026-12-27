(* BSIM7_10143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95692526589 ops=32404480 p=12 *)
Lemma bsim_10143_00 : halts (TM_from_str "1RB0LG_1LC1LD_1LA1LB_---0LE_1RF1LE_0RA1RG_0RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32404496). vm_cast_no_check (eq_refl (Some true)). Qed.
