(* BSIM7_2186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98978651268125 ops=30844432 p=12 *)
Lemma bsim_2186_00 : halts (TM_from_str "1RB0LF_1LC1LB_1RA0RD_0LB0LE_1LA---_1LD1RG_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30844448). vm_cast_no_check (eq_refl (Some true)). Qed.
