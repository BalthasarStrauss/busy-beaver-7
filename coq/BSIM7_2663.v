(* BSIM7_2663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47540128999953 ops=34824549 p=12 *)
Lemma bsim_2663_00 : halts (TM_from_str "1RB1RF_1RC1RG_1RD---_1LE1LD_1RA0LD_1RA0RE_0RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34824565). vm_cast_no_check (eq_refl (Some true)). Qed.
