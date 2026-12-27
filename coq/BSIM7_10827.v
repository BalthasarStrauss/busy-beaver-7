(* BSIM7_10827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=221510074430236 ops=45469655 p=12 *)
Lemma bsim_10827_00 : halts (TM_from_str "1RB1RG_1RC1LD_1LB0RD_1RA0LE_1RF0RC_0LB0RE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45469671). vm_cast_no_check (eq_refl (Some true)). Qed.
