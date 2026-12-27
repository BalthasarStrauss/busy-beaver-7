(* BSIM7_4135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39210263764643 ops=35340121 p=8 *)
Lemma bsim_4135_00 : halts (TM_from_str "1RB0LD_1RC---_0RD0RF_0RE0LA_1LE0LD_0RD0RG_0RB1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35340137). vm_cast_no_check (eq_refl (Some true)). Qed.
