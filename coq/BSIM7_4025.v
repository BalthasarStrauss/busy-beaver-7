(* BSIM7_4025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30123755425285 ops=22286581 p=12 *)
Lemma bsim_4025_00 : halts (TM_from_str "1RB0RF_0RC0RG_1RD0RD_1LE0LD_1RA1LD_0RE0LA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22286597). vm_cast_no_check (eq_refl (Some true)). Qed.
