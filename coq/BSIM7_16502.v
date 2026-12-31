(* BSIM7_16502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40696780537787 ops=22070082 p=12 *)
Lemma bsim_16502_00 : halts (TM_from_str "1RB---_1LC0RE_1RA1LD_0LC1RF_0RD1RE_0LF0LG_1LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22070098). vm_cast_no_check (eq_refl (Some true)). Qed.
