(* BSIM7_3619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139099356471 ops=39693535 p=12 *)
Lemma bsim_3619_00 : halts (TM_from_str "1RB1RC_0LC1RF_0RA1LD_1LE0LA_1RE1LB_1RG1RD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39693551). vm_cast_no_check (eq_refl (Some true)). Qed.
