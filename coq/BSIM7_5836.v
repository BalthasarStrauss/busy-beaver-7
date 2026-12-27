(* BSIM7_5836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111541599284187 ops=34342108 p=7 *)
Lemma bsim_5836_00 : halts (TM_from_str "1RB0LE_1LC1RF_0LG0LD_0RE0RD_0LF1LG_0RC1LD_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
