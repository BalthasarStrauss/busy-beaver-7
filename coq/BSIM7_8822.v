(* BSIM7_8822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74878377785324 ops=40701524 p=7 *)
Lemma bsim_8822_00 : halts (TM_from_str "1RB0LD_0RC0LC_0RD1RE_1RE0LF_1LA1RF_1RG0LF_1RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40701540). vm_cast_no_check (eq_refl (Some true)). Qed.
