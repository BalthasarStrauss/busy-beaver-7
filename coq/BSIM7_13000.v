(* BSIM7_13000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8936689047414 ops=25933984 p=12 *)
Lemma bsim_13000_00 : halts (TM_from_str "1RB0LB_1RC0LD_1LA0RG_1LE0RD_1LF---_0LA0RC_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25934000). vm_cast_no_check (eq_refl (Some true)). Qed.
