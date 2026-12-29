(* BSIM7_4404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16449247844 ops=51763138 p=4 *)
Lemma bsim_4404_00 : halts (TM_from_str "1RB0LF_0RC0RF_1LD1RB_0LE0LD_0LF0LC_1RG---_0RA1RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 51763154). vm_cast_no_check (eq_refl (Some true)). Qed.
