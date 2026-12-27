(* BSIM7_5236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187802077196554 ops=26032847 p=12 *)
Lemma bsim_5236_00 : halts (TM_from_str "1RB0LE_1LC1LB_1RD1LD_0RA0RD_0LF0LG_0LC1LA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26032863). vm_cast_no_check (eq_refl (Some true)). Qed.
