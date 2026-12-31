(* BSIM7_17634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26371194255422 ops=21488125 p=12 *)
Lemma bsim_17634_00 : halts (TM_from_str "1RB1LD_1LC1RE_1LA0RA_0RE---_0LC1LF_0LG0RB_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21488141). vm_cast_no_check (eq_refl (Some true)). Qed.
