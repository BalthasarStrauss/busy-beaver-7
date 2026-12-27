(* BSIM7_7276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82393978264 ops=27876786 p=12 *)
Lemma bsim_7276_00 : halts (TM_from_str "1RB1LE_1RC1RA_1LD1LF_1LA1LD_0RF0LA_---1RG_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27876802). vm_cast_no_check (eq_refl (Some true)). Qed.
