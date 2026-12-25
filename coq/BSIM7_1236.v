(* BSIM7_1236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49140419820 ops=22073417 p=6 *)
Lemma bsim_1236_00 : halts (TM_from_str "1RB1LE_0LC1RG_1LA0RD_0RE0RG_1LF0LB_1LD---_1RC0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22073433). vm_cast_no_check (eq_refl (Some true)). Qed.
