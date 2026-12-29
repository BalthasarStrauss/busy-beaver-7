(* BSIM7_6202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=328535417767136 ops=98395073 p=12 *)
Lemma bsim_6202_00 : halts (TM_from_str "1RB---_1LC1RG_1LE1LD_1LC1LA_1LF0RF_1RG0LC_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 98395089). vm_cast_no_check (eq_refl (Some true)). Qed.
