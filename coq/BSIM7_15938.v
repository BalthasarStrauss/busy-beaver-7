(* BSIM7_15938.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4705256959433 ops=27771229 p=8 *)
Lemma bsim_15938_00 : halts (TM_from_str "1RB0RC_1LC0LG_1RA1LD_1RE1RG_---1RF_0RE0LA_1LB1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27771245). vm_cast_no_check (eq_refl (Some true)). Qed.
