(* BSIM7_16841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39926015257209 ops=23112270 p=12 *)
Lemma bsim_16841_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LC0LD_1LE0RA_1LG1LF_0LB---_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23112286). vm_cast_no_check (eq_refl (Some true)). Qed.
