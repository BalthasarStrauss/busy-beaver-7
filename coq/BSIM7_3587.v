(* BSIM7_3587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=170451830158969 ops=37164470 p=5 *)
Lemma bsim_3587_00 : halts (TM_from_str "1RB0RD_0LC1RA_1RD1LC_1RE0LE_1RF0LB_1LG1RG_---0LA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 37164486). vm_cast_no_check (eq_refl (Some true)). Qed.
