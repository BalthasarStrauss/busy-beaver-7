(* BSIM7_14922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10636543596501 ops=26155247 p=12 *)
Lemma bsim_14922_00 : halts (TM_from_str "1RB0RG_1LC1RF_0RD0LC_1LB0RE_---1LA_1LA1RF_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26155263). vm_cast_no_check (eq_refl (Some true)). Qed.
