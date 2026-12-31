(* BSIM7_18161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51746457530 ops=21217730 p=12 *)
Lemma bsim_18161_00 : halts (TM_from_str "1RB1RF_1LC1RD_1LA1LB_1RG1RE_0RA0LC_0LD1LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21217746). vm_cast_no_check (eq_refl (Some true)). Qed.
