(* BSIM7_2060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773937326740 ops=29471585 p=12 *)
Lemma bsim_2060_00 : halts (TM_from_str "1RB0LG_1LC0RF_0LD0LC_1RE1RB_0RA0RG_0LG1RD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471601). vm_cast_no_check (eq_refl (Some true)). Qed.
