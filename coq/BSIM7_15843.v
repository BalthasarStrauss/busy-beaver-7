(* BSIM7_15843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35886766955987 ops=27636359 p=10 *)
Lemma bsim_15843_00 : halts (TM_from_str "1RB0RD_1RC0LD_1LB1RF_1RF0LE_1LD0LD_1RA0RG_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27636375). vm_cast_no_check (eq_refl (Some true)). Qed.
