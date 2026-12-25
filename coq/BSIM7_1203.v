(* BSIM7_1203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39921231363 ops=21212258 p=12 *)
Lemma bsim_1203_00 : halts (TM_from_str "1RB1LF_0LC---_1LA0LD_1RE1RG_0LA1RD_0LG0LD_0RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212274). vm_cast_no_check (eq_refl (Some true)). Qed.
