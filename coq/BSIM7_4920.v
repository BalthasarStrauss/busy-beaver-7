(* BSIM7_4920.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4920) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=299342592394243 ops=26862480 p=10 *)
Lemma bsim_4920_00 : halts (TM_from_str "1RB0RE_1LC0RF_1RE1LD_1LB0LC_1RA0LD_1RG1RE_---1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26862496). vm_cast_no_check (eq_refl (Some true)). Qed.
