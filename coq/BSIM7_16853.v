(* BSIM7_16853.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90369073128370 ops=23168284 p=12 *)
Lemma bsim_16853_00 : halts (TM_from_str "1RB0RC_1RC---_0RD1RE_0RE0LF_1LF1LG_1LD0LD_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23168300). vm_cast_no_check (eq_refl (Some true)). Qed.
