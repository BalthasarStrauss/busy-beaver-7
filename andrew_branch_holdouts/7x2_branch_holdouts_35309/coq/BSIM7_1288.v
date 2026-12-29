(* BSIM7_1288.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=514722177579 ops=2378704 p=9 *)
Lemma bsim_1288_00 : halts (TM_from_str "1RB1LF_0LC1LG_0RE1LD_1LE1RF_1RC0LA_1LB0RF_---1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 2378720). vm_cast_no_check (eq_refl (Some true)). Qed.
