(* BSIM7_16072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30626273658747 ops=23038467 p=12 *)
Lemma bsim_16072_00 : halts (TM_from_str "1RB1LA_1LC1LE_0RE0LD_0LB1LG_1LA1RF_1LB0RF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23038483). vm_cast_no_check (eq_refl (Some true)). Qed.
