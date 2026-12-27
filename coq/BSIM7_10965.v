(* BSIM7_10965.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572211091387 ops=46401231 p=12 *)
Lemma bsim_10965_00 : halts (TM_from_str "1RB1RG_1LC0RC_1RA0RD_0RF1LE_0LD0LE_1RG---_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46401247). vm_cast_no_check (eq_refl (Some true)). Qed.
