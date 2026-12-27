(* BSIM7_4836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78487772434681 ops=30236733 p=12 *)
Lemma bsim_4836_00 : halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_0LB1LG_1LB0RF_1LA0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30236749). vm_cast_no_check (eq_refl (Some true)). Qed.
