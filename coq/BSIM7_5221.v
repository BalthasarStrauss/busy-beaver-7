(* BSIM7_5221.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5221) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47285791836799 ops=23646497 p=12 *)
Lemma bsim_5221_00 : halts (TM_from_str "1RB0LF_1RC0RA_1RD0RG_1RE1LB_1LD0RC_1LA0LF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23646513). vm_cast_no_check (eq_refl (Some true)). Qed.
