(* BSIM7_16032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61809220132 ops=27876786 p=12 *)
Lemma bsim_16032_00 : halts (TM_from_str "1RB1LE_1RC1RA_1LD0LB_1LA1LD_0RF0LA_---1RG_0RF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27876802). vm_cast_no_check (eq_refl (Some true)). Qed.
