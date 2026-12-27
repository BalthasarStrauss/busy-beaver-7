(* BSIM7_2199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33899663138770 ops=30986139 p=6 *)
Lemma bsim_2199_00 : halts (TM_from_str "1RB1LC_1RC1RG_1RD0LC_1LA0RE_---1RF_0RA1RF_1RA1LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30986155). vm_cast_no_check (eq_refl (Some true)). Qed.
