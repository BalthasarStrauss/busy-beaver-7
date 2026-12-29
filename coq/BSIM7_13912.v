(* BSIM7_13912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28430495682 ops=23013855 p=12 *)
Lemma bsim_13912_00 : halts (TM_from_str "1RB0LB_1LA1LC_---1RD_1RG1LE_1LD0RF_1LB1RE_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23013871). vm_cast_no_check (eq_refl (Some true)). Qed.
