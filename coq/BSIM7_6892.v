(* BSIM7_6892.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1179765145978 ops=32974539 p=9 *)
Lemma bsim_6892_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_0RE0RG_0RG1RC_0LA---_0RA0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 32974555). vm_cast_no_check (eq_refl (Some true)). Qed.
