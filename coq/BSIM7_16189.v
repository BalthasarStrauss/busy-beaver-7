(* BSIM7_16189.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790807215802 ops=20760798 p=12 *)
Lemma bsim_16189_00 : halts (TM_from_str "1RB0LC_1RC0RG_1LD---_1LE1LD_0LF1LA_0RA1LF_1LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760814). vm_cast_no_check (eq_refl (Some true)). Qed.
