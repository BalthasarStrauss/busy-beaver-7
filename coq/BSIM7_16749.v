(* BSIM7_16749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16126081131699 ops=22878642 p=9 *)
Lemma bsim_16749_00 : halts (TM_from_str "1RB0LE_0RC1RA_1LD0RA_0RE---_1LG1LF_1LC1LE_0LA0LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22878658). vm_cast_no_check (eq_refl (Some true)). Qed.
