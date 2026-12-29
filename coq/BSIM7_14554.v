(* BSIM7_14554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93825104087305 ops=25351562 p=10 *)
Lemma bsim_14554_00 : halts (TM_from_str "1RB0LB_1LC1RF_1LE1LD_0RA0LC_0LD0RD_0RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25351578). vm_cast_no_check (eq_refl (Some true)). Qed.
