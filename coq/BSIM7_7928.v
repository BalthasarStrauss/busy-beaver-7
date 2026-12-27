(* BSIM7_7928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6078778614099 ops=34187528 p=9 *)
Lemma bsim_7928_00 : halts (TM_from_str "1RB0LE_0RC1RF_0LD0RA_1LA1LG_0LD0LD_1RA---_0LF0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 34187544). vm_cast_no_check (eq_refl (Some true)). Qed.
