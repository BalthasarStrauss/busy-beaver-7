(* BSIM7_3972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110053875544421 ops=29859160 p=12 *)
Lemma bsim_3972_00 : halts (TM_from_str "1RB0LD_1RC1RE_0RD---_1LA1LD_1LF0LF_1RG1RF_1LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29859176). vm_cast_no_check (eq_refl (Some true)). Qed.
