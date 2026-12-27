(* BSIM7_8375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233296583924051 ops=39365191 p=12 *)
Lemma bsim_8375_00 : halts (TM_from_str "1RB---_0LC0RB_0RE0RD_1LC1LA_0RD1LF_0LG1LD_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39365207). vm_cast_no_check (eq_refl (Some true)). Qed.
