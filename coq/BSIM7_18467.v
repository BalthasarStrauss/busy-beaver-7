(* BSIM7_18467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1410467632089 ops=23372618 p=4 *)
Lemma bsim_18467_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1LA0LA_1RB1RA_1RB1RG_0RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23372634). vm_cast_no_check (eq_refl (Some true)). Qed.
