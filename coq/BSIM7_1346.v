(* BSIM7_1346.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19586069741102 ops=22697094 p=10 *)
Lemma bsim_1346_00 : halts (TM_from_str "1RB1RE_1LC---_0RE1LD_1RA0LF_0RD1RF_0RG1LD_0LB0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22697110). vm_cast_no_check (eq_refl (Some true)). Qed.
