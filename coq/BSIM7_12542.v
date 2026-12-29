(* BSIM7_12542.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12542) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159754972489004 ops=34999693 p=9 *)
Lemma bsim_12542_00 : halts (TM_from_str "1RB1LB_1LC0RE_1LF0LD_1LA0RF_1RB0RE_0RF0LG_0LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 34999709). vm_cast_no_check (eq_refl (Some true)). Qed.
