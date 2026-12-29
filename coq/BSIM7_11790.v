(* BSIM7_11790.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11790) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135250862038 ops=23731926 p=12 *)
Lemma bsim_11790_00 : halts (TM_from_str "1RB1LC_1RC0RD_0LD0RG_1LG1RE_0RF---_1RG0LA_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23731942). vm_cast_no_check (eq_refl (Some true)). Qed.
