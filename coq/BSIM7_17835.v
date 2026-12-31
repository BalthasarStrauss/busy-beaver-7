(* BSIM7_17835.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17835) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200795608463 ops=24890589 p=12 *)
Lemma bsim_17835_00 : halts (TM_from_str "1RB0LF_1RC0LD_1RD0RF_1LB0RE_1LD---_1RG1RA_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24890605). vm_cast_no_check (eq_refl (Some true)). Qed.
