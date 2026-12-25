(* BSIM7_1209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5922455002818 ops=21605774 p=10 *)
Lemma bsim_1209_00 : halts (TM_from_str "1RB0LE_0RC1RG_1RD1RB_1LA0RF_1LF1LA_1RA0RA_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21605790). vm_cast_no_check (eq_refl (Some true)). Qed.
