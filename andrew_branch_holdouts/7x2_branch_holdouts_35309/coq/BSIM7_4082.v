(* BSIM7_4082.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4082) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75091346901642 ops=43194399 p=12 *)
Lemma bsim_4082_00 : halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LC_1RA1RF_0RE1RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43194415). vm_cast_no_check (eq_refl (Some true)). Qed.
