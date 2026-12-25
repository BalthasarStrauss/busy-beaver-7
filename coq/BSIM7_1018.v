(* BSIM7_1018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=330197781889708 ops=37838998 p=12 *)
Lemma bsim_1018_00 : halts (TM_from_str "1RB0LE_1LC0RF_1LA1RD_1RB1LE_0LB0LC_1RB0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37839014). vm_cast_no_check (eq_refl (Some true)). Qed.
