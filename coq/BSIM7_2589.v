(* BSIM7_2589.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25742076413739 ops=27504413 p=12 *)
Lemma bsim_2589_00 : halts (TM_from_str "1RB1LF_1RC1LD_0LB0RG_0LA1LE_1RA1LD_---0LE_0RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27504429). vm_cast_no_check (eq_refl (Some true)). Qed.
