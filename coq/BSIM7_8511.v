(* BSIM7_8511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98250175128 ops=40236558 p=7 *)
Lemma bsim_8511_00 : halts (TM_from_str "1RB---_0LC1RE_1RG1RD_0LB1LD_0LF0RG_0LD1LE_0RC0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40236574). vm_cast_no_check (eq_refl (Some true)). Qed.
