(* BSIM7_6046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107763040367539 ops=37228096 p=8 *)
Lemma bsim_6046_00 : halts (TM_from_str "1RB0RE_1RC1RF_0LD1LA_0LE1LD_1RA0LB_0RG0RC_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37228112). vm_cast_no_check (eq_refl (Some true)). Qed.
