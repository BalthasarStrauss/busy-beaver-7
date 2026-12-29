(* BSIM7_7435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2372561352888767 ops=313032288 p=12 *)
Lemma bsim_7435_00 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB0RF_1LA0LE_0RG0RE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 313032304). vm_cast_no_check (eq_refl (Some true)). Qed.
