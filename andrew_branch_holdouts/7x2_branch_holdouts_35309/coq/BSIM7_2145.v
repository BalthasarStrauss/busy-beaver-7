(* BSIM7_2145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5883945479805 ops=9324465 p=12 *)
Lemma bsim_2145_00 : halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RA_1LC0RF_1RG---_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 9324481). vm_cast_no_check (eq_refl (Some true)). Qed.
