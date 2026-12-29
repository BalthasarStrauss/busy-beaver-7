(* BSIM7_3659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37370920365 ops=32413101 p=12 *)
Lemma bsim_3659_00 : halts (TM_from_str "1RB---_1LC0LE_1RA0LD_1LE1LB_1RF1LE_0RE0RG_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32413117). vm_cast_no_check (eq_refl (Some true)). Qed.
