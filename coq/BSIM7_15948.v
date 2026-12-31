(* BSIM7_15948.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15948) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22486141413930 ops=27857376 p=12 *)
Lemma bsim_15948_00 : halts (TM_from_str "1RB0RF_0RC0LD_1LD1RE_1LB0LD_1RA0RD_0RB0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27857392). vm_cast_no_check (eq_refl (Some true)). Qed.
