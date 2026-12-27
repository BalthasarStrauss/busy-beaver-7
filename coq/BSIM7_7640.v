(* BSIM7_7640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17592412797268 ops=26563017 p=12 *)
Lemma bsim_7640_00 : halts (TM_from_str "1RB1LA_0RC1RE_0LC1LD_1RE0LD_1LC0RF_1RG1RA_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26563033). vm_cast_no_check (eq_refl (Some true)). Qed.
