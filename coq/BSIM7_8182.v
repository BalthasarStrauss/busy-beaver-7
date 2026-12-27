(* BSIM7_8182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31218632856149 ops=38059700 p=12 *)
Lemma bsim_8182_00 : halts (TM_from_str "1RB0LC_1LC1RF_1RG0LD_1LE1RB_1RB1LA_1LG0RB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38059716). vm_cast_no_check (eq_refl (Some true)). Qed.
