(* BSIM7_15306.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34886954593075 ops=21513364 p=10 *)
Lemma bsim_15306_00 : halts (TM_from_str "1RB0RF_1RC1RF_1RD0LE_1LE0RG_0LC1LA_1LE1RA_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21513380). vm_cast_no_check (eq_refl (Some true)). Qed.
