(* BSIM7_4537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136113505810 ops=22976825 p=12 *)
Lemma bsim_4537_00 : halts (TM_from_str "1RB0RB_1LC1LD_1LE1LD_1RD0RA_1LF1LG_0RE0LC_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22976841). vm_cast_no_check (eq_refl (Some true)). Qed.
