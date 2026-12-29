(* BSIM7_14243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13151132005268 ops=22135640 p=9 *)
Lemma bsim_14243_00 : halts (TM_from_str "1RB1LF_0RC0RD_0RD---_1RE0RD_1LA0RA_0LG0LD_1LE0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135656). vm_cast_no_check (eq_refl (Some true)). Qed.
