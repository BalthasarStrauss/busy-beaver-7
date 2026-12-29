(* BSIM7_12266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25629837724423 ops=22817443 p=12 *)
Lemma bsim_12266_00 : halts (TM_from_str "1RB---_0LC0RG_0LF0RD_1RE0LF_1LD1RA_1LD0LF_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22817459). vm_cast_no_check (eq_refl (Some true)). Qed.
