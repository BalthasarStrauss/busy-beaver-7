(* BSIM7_12292.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12292) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78762421316 ops=25404145 p=12 *)
Lemma bsim_12292_00 : halts (TM_from_str "1RB0RE_0LC0RG_1LD1LC_1RA1LB_0RF1LE_---1RD_0LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25404161). vm_cast_no_check (eq_refl (Some true)). Qed.
