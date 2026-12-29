(* BSIM7_11616.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11616) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32701957976 ops=40419366 p=8 *)
Lemma bsim_11616_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LD1RF_1LA0RE_1LC1RD_0LG1RG_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40419382). vm_cast_no_check (eq_refl (Some true)). Qed.
