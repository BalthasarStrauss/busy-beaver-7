(* BSIM7_2379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74405668770 ops=33020843 p=12 *)
Lemma bsim_2379_00 : halts (TM_from_str "1RB1LC_1LC---_0LG0LD_1RE0LA_1RF0RC_1RA1LG_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33020859). vm_cast_no_check (eq_refl (Some true)). Qed.
