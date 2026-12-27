(* BSIM7_7832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52509865459403 ops=31986562 p=10 *)
Lemma bsim_7832_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA0RD_1LA0LA_0RG1RF_0RA1RB_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31986578). vm_cast_no_check (eq_refl (Some true)). Qed.
