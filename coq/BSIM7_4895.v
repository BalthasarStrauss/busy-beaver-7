(* BSIM7_4895.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2050314943890 ops=24129127 p=12 *)
Lemma bsim_4895_00 : halts (TM_from_str "1RB0LC_0RC---_1RD0LF_0RE1RA_1RF0RC_1RG1LF_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24129143). vm_cast_no_check (eq_refl (Some true)). Qed.
