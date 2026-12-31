(* BSIM7_17227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21182286114283 ops=21444256 p=12 *)
Lemma bsim_17227_00 : halts (TM_from_str "1RB0RC_1LC0RF_0LD0LC_1RE0LA_0RA1LD_1RE1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21444272). vm_cast_no_check (eq_refl (Some true)). Qed.
