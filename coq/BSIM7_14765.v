(* BSIM7_14765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23806126589495 ops=22333624 p=12 *)
Lemma bsim_14765_00 : halts (TM_from_str "1RB0LD_1LC0LC_0LA0RA_1LE---_1RF1LB_0LG0RF_0RE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22333640). vm_cast_no_check (eq_refl (Some true)). Qed.
