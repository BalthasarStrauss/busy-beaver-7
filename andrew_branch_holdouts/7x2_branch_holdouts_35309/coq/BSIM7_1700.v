(* BSIM7_1700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=691791200112 ops=4145324 p=12 *)
Lemma bsim_1700_00 : halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LC_1RA0RF_1LA1RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4145340). vm_cast_no_check (eq_refl (Some true)). Qed.
