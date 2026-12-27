(* BSIM7_2342.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2342) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75212249337403 ops=32651235 p=10 *)
Lemma bsim_2342_00 : halts (TM_from_str "1RB---_0LC1RF_1LD1LC_1RE0LC_0RA1RB_0RD1RG_1LE0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32651251). vm_cast_no_check (eq_refl (Some true)). Qed.
