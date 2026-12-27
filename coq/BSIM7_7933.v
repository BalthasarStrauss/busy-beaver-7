(* BSIM7_7933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97123708216639 ops=34317758 p=6 *)
Lemma bsim_7933_00 : halts (TM_from_str "1RB0LA_0LC1RD_1RG1LA_0RE---_1RF1LC_1RC0LB_1LA0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34317774). vm_cast_no_check (eq_refl (Some true)). Qed.
