(* BSIM7_18288.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37865999360666 ops=22387648 p=12 *)
Lemma bsim_18288_00 : halts (TM_from_str "1RB0RA_1LC1LE_1RD0LB_0LC0RE_1RF0LD_0RF1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22387664). vm_cast_no_check (eq_refl (Some true)). Qed.
