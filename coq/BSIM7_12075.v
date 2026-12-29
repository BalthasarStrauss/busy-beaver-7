(* BSIM7_12075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140670538461428 ops=37390644 p=12 *)
Lemma bsim_12075_00 : halts (TM_from_str "1RB0LE_1RC0RF_1LD0RE_1LB0LD_1RA0RA_1RC1RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37390660). vm_cast_no_check (eq_refl (Some true)). Qed.
