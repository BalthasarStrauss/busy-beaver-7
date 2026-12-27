(* BSIM7_6633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92359327041284 ops=37683176 p=12 *)
Lemma bsim_6633_00 : halts (TM_from_str "1RB1RF_1RC0LG_1LD0LB_1LE0LC_0RA0LB_0RG0RE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37683192). vm_cast_no_check (eq_refl (Some true)). Qed.
