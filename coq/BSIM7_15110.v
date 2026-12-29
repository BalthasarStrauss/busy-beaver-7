(* BSIM7_15110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134731022839996 ops=20760798 p=12 *)
Lemma bsim_15110_00 : halts (TM_from_str "1RB0RF_1LB1LC_0LD1LE_0RE1LD_1RA0LG_1LG0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760814). vm_cast_no_check (eq_refl (Some true)). Qed.
