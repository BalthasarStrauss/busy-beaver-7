(* BSIM7_4927.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4927) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35736618222310 ops=27819118 p=12 *)
Lemma bsim_4927_00 : halts (TM_from_str "1RB1RF_1LC0RA_---1LD_0LE1LG_1RA0LE_1LG1RA_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27819134). vm_cast_no_check (eq_refl (Some true)). Qed.
