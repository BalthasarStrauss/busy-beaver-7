(* BSIM7_6296.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47439472043 ops=114546329 p=4 *)
Lemma bsim_6296_00 : halts (TM_from_str "1RB1LG_0RC0RB_1RD0RA_0LE---_1LG0RF_1LD0RE_0LA0LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 114546345). vm_cast_no_check (eq_refl (Some true)). Qed.
