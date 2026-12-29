(* BSIM7_1610.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=500406335802 ops=3525468 p=12 *)
Lemma bsim_1610_00 : halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LC_1RA0RF_1LA0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3525484). vm_cast_no_check (eq_refl (Some true)). Qed.
