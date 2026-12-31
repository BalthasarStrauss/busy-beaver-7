(* BSIM7_16810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28453721173 ops=23029761 p=12 *)
Lemma bsim_16810_00 : halts (TM_from_str "1RB1LF_1LC1LD_1RD0LB_1LE1RD_---1LF_1LA0RG_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029777). vm_cast_no_check (eq_refl (Some true)). Qed.
