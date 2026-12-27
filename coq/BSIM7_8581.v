(* BSIM7_8581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25912308711 ops=28922124 p=12 *)
Lemma bsim_8581_00 : halts (TM_from_str "1RB0RC_1LC1LD_1RF0LD_1LA0LE_0RF1LC_0LB0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28922140). vm_cast_no_check (eq_refl (Some true)). Qed.
