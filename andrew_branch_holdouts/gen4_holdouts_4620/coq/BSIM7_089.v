(* BSIM7_089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 89) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17397627108 ops=264738956 p=12 *)
Lemma bsim_089_00 : halts (TM_from_str "1RB1RC_1LA1RF_1LE0RD_1LE0RB_1LF0LG_1RA0LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264738972). vm_cast_no_check (eq_refl (Some true)). Qed.
