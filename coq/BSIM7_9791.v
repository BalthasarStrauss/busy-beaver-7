(* BSIM7_9791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175922003062347 ops=42921985 p=8 *)
Lemma bsim_9791_00 : halts (TM_from_str "1RB1RG_1LC0LE_1RG0LD_1RA1LF_1LC0RD_1LE---_0RA0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42922001). vm_cast_no_check (eq_refl (Some true)). Qed.
