(* BSIM7_12063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50527944806605 ops=36337430 p=12 *)
Lemma bsim_12063_00 : halts (TM_from_str "1RB---_0LC1LB_0LD1LA_1LE0LD_1RF0RG_0RF0RE_1LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36337446). vm_cast_no_check (eq_refl (Some true)). Qed.
