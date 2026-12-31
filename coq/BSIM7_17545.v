(* BSIM7_17545.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10267964152301 ops=22069528 p=12 *)
Lemma bsim_17545_00 : halts (TM_from_str "1RB1LC_0LA---_1RD0LA_1RG1RE_0RF1RA_0RC0LG_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22069544). vm_cast_no_check (eq_refl (Some true)). Qed.
