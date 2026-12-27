(* BSIM7_4142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=433030069108940 ops=35714856 p=9 *)
Lemma bsim_4142_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_1LC1LC_0RA1RF_1RG---_0LB1RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35714872). vm_cast_no_check (eq_refl (Some true)). Qed.
