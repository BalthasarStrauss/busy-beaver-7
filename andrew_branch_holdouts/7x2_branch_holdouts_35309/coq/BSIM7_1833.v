(* BSIM7_1833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1795857371723 ops=6115947 p=12 *)
Lemma bsim_1833_00 : halts (TM_from_str "1RB---_0LC1LF_1RE0LD_0LC1LA_0RF0RE_1LG1RE_1LB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6115963). vm_cast_no_check (eq_refl (Some true)). Qed.
