(* BSIM7_3697.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77306687221934 ops=25481809 p=9 *)
Lemma bsim_3697_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD0LD_1RB0LG_1RF1RD_0RA0RB_1LC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25481825). vm_cast_no_check (eq_refl (Some true)). Qed.
