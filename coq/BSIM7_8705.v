(* BSIM7_8705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154619105775714 ops=40436404 p=12 *)
Lemma bsim_8705_00 : halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_0RG1RE_1RF0RF_1RA1RD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40436420). vm_cast_no_check (eq_refl (Some true)). Qed.
