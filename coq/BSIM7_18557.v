(* BSIM7_18557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907566623442 ops=23539276 p=4 *)
Lemma bsim_18557_00 : halts (TM_from_str "1RB1LG_1LC1RC_1LD0RB_1LA0LE_1LF1RF_1LC0RE_1RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23539292). vm_cast_no_check (eq_refl (Some true)). Qed.
