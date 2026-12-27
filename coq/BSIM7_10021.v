(* BSIM7_10021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571963198233 ops=43740792 p=12 *)
Lemma bsim_10021_00 : halts (TM_from_str "1RB0LB_1LC1RF_1LE1LD_1LC0RA_1RA0LG_0RB0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
