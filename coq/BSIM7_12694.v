(* BSIM7_12694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106934445304090 ops=29645662 p=10 *)
Lemma bsim_12694_00 : halts (TM_from_str "1RB0LA_0RC0RD_1LD0RB_1LE1RB_0LA0RF_0LD1LG_0LF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29645678). vm_cast_no_check (eq_refl (Some true)). Qed.
