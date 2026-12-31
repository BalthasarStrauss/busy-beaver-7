(* BSIM7_16174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31112460147273 ops=20736999 p=12 *)
Lemma bsim_16174_00 : halts (TM_from_str "1RB0LC_1LA1LD_0RB---_1RG0LE_1RF0LF_1LE1LB_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20737015). vm_cast_no_check (eq_refl (Some true)). Qed.
