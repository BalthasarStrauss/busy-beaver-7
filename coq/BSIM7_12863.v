(* BSIM7_12863.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83424970906920 ops=31594831 p=12 *)
Lemma bsim_12863_00 : halts (TM_from_str "1RB1LB_1RC0LA_0RD0RE_1LB1RF_1LD0RB_0RG1RD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31594847). vm_cast_no_check (eq_refl (Some true)). Qed.
