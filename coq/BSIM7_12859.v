(* BSIM7_12859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4315084183773 ops=31377535 p=9 *)
Lemma bsim_12859_00 : halts (TM_from_str "1RB1LF_1LC1RD_0LA0LD_1RE0RA_1LA---_0RG0LC_1RB1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 31377551). vm_cast_no_check (eq_refl (Some true)). Qed.
