(* BSIM7_12920.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12920) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77808905866531 ops=40504006 p=7 *)
Lemma bsim_12920_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE1RA_1RF1LA_0RA1RG_1RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40504022). vm_cast_no_check (eq_refl (Some true)). Qed.
