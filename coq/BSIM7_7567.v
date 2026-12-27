(* BSIM7_7567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49993298326 ops=24697834 p=12 *)
Lemma bsim_7567_00 : halts (TM_from_str "1RB1LA_1LC1RF_1RG0LD_1LE1LC_0RB0LF_0RA1RD_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24697850). vm_cast_no_check (eq_refl (Some true)). Qed.
