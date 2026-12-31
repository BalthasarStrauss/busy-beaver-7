(* BSIM7_18737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36300951195 ops=24534842 p=12 *)
Lemma bsim_18737_00 : halts (TM_from_str "1RB0RE_1RC1RF_1RD0RA_1LD1LE_0LF0LD_0RB1RG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24534858). vm_cast_no_check (eq_refl (Some true)). Qed.
