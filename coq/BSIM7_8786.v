(* BSIM7_8786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66646729874 ops=40506709 p=12 *)
Lemma bsim_8786_00 : halts (TM_from_str "1RB1LF_1LC0RG_0RE1LD_1LB1RF_0LF1RE_1LA0RD_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40506725). vm_cast_no_check (eq_refl (Some true)). Qed.
