(* BSIM7_3782.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8158713937609 ops=21242194 p=8 *)
Lemma bsim_3782_00 : halts (TM_from_str "1RB1LG_1LC1RE_1LA1RD_1LD0LC_0RF---_0LB1RF_1LF0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21242210). vm_cast_no_check (eq_refl (Some true)). Qed.
