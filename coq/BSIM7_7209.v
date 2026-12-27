(* BSIM7_7209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36160832151180 ops=36736429 p=12 *)
Lemma bsim_7209_00 : halts (TM_from_str "1RB0RF_0RC0RA_1LD1LG_0LE0LC_0LF1LD_1RF0LB_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36736445). vm_cast_no_check (eq_refl (Some true)). Qed.
