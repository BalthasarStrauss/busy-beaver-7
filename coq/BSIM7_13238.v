(* BSIM7_13238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88043088499322 ops=36494000 p=12 *)
Lemma bsim_13238_00 : halts (TM_from_str "1RB1LC_1LC1LB_1RC0LD_1LE0RG_1LF1LA_0LG---_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36494016). vm_cast_no_check (eq_refl (Some true)). Qed.
