(* BSIM7_1781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2138918367292 ops=5621707 p=12 *)
Lemma bsim_1781_00 : halts (TM_from_str "1RB0LG_1LC0LE_1RB0RD_1RF1LB_0LA1LD_0RE0RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 5621723). vm_cast_no_check (eq_refl (Some true)). Qed.
