(* BSIM7_9194.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9194) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112336338589 ops=37211389 p=12 *)
Lemma bsim_9194_00 : halts (TM_from_str "1RB1LF_1RC1RF_1RD0RE_1LC1RA_1RG1LD_0LD0LA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37211405). vm_cast_no_check (eq_refl (Some true)). Qed.
