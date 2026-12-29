(* BSIM7_12070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26333427342 ops=36815390 p=12 *)
Lemma bsim_12070_00 : halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LA1LB_1RF0RA_---1RG_1RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36815406). vm_cast_no_check (eq_refl (Some true)). Qed.
