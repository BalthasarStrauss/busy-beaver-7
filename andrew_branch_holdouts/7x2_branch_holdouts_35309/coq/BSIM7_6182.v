(* BSIM7_6182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65065215304 ops=95588587 p=4 *)
Lemma bsim_6182_00 : halts (TM_from_str "1RB1RE_1LC---_1LD1RC_0LA0LE_1LG1RF_0RE0RA_0LD0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 95588603). vm_cast_no_check (eq_refl (Some true)). Qed.
