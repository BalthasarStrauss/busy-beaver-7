(* BSIM7_2676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49984425287844 ops=21392527 p=12 *)
Lemma bsim_2676_00 : halts (TM_from_str "1RB0LG_1LC1RC_0RE1RD_1LA0RB_0RF1LA_1RG---_1LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21392543). vm_cast_no_check (eq_refl (Some true)). Qed.
