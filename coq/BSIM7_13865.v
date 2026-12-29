(* BSIM7_13865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20910345650460 ops=22877289 p=6 *)
Lemma bsim_13865_00 : halts (TM_from_str "1RB0RE_1LC1LE_0RE1LD_1LB0LG_1RA1RF_1LF0LA_1LD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22877305). vm_cast_no_check (eq_refl (Some true)). Qed.
