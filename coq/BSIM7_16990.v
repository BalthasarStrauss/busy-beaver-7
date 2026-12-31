(* BSIM7_16990.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59373760032194 ops=21627078 p=12 *)
Lemma bsim_16990_00 : halts (TM_from_str "1RB0LB_0LC0RE_---1LD_0LE1LF_1RA1RF_1LG1LA_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21627094). vm_cast_no_check (eq_refl (Some true)). Qed.
