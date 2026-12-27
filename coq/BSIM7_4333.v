(* BSIM7_4333.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4333) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86152396784458 ops=28788720 p=10 *)
Lemma bsim_4333_00 : halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RF_1RG0RD_1RB0RC_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28788736). vm_cast_no_check (eq_refl (Some true)). Qed.
