(* BSIM7_9131.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79164937867172 ops=28754010 p=12 *)
Lemma bsim_9131_00 : halts (TM_from_str "1RB0LF_0RC0RA_1LD---_1RE1LA_1LF0RD_1LA0LG_0LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28754026). vm_cast_no_check (eq_refl (Some true)). Qed.
