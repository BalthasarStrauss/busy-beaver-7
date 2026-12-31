(* BSIM7_18825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907592672069 ops=25098502 p=4 *)
Lemma bsim_18825_00 : halts (TM_from_str "1RB1LG_1RC0LA_1RD0LG_1RE0RA_0LE1RF_1LB---_1RC1LC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25098518). vm_cast_no_check (eq_refl (Some true)). Qed.
