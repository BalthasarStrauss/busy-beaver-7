(* BSIM7_3702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91259408273295 ops=25792530 p=12 *)
Lemma bsim_3702_00 : halts (TM_from_str "1RB0LA_1RC---_1LD0LD_1RG0RE_1RD1LF_1LA0RC_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25792546). vm_cast_no_check (eq_refl (Some true)). Qed.
