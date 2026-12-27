(* BSIM7_10590.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=320831351763078 ops=26802607 p=12 *)
Lemma bsim_10590_00 : halts (TM_from_str "1RB0RG_1LC1RA_0RB1LD_1RE0LE_0LG1LF_---1RA_0LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26802623). vm_cast_no_check (eq_refl (Some true)). Qed.
