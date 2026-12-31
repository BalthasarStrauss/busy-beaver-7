(* BSIM7_18470.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78698966989070 ops=23378894 p=12 *)
Lemma bsim_18470_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_1RC0LD_---1RD_1LG0RC_1LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23378910). vm_cast_no_check (eq_refl (Some true)). Qed.
