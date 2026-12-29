(* BSIM7_6484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1704713569331252 ops=141436333 p=8 *)
Lemma bsim_6484_00 : halts (TM_from_str "1RB0RC_1LC0RE_0LD1LB_1RA1LG_1RF0LB_1RA0RF_0RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 141436349). vm_cast_no_check (eq_refl (Some true)). Qed.
