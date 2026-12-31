(* BSIM7_16305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7070864293239 ops=21242194 p=8 *)
Lemma bsim_16305_00 : halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LA1RB_0RF1RF_0LB1RE_1LB0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21242210). vm_cast_no_check (eq_refl (Some true)). Qed.
