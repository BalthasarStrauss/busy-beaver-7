(* BSIM7_17097.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17097) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468468990414 ops=23632250 p=12 *)
Lemma bsim_17097_00 : halts (TM_from_str "1RB---_1LB0LC_1LA1LD_1LE0RG_1RF0LG_0LB1RD_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23632266). vm_cast_no_check (eq_refl (Some true)). Qed.
