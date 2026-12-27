(* BSIM7_1903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96304663772 ops=27503095 p=12 *)
Lemma bsim_1903_00 : halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_1LB1LG_1LF0RA_1RB0RE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27503111). vm_cast_no_check (eq_refl (Some true)). Qed.
