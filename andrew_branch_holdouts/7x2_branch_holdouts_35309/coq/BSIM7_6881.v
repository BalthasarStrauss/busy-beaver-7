(* BSIM7_6881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=207732926167 ops=228238858 p=4 *)
Lemma bsim_6881_00 : halts (TM_from_str "1RB1RC_1LC---_1LD1RC_0LA0LE_1LG1RF_0RE0RA_0LD0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 228238874). vm_cast_no_check (eq_refl (Some true)). Qed.
