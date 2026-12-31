(* BSIM7_17342.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17342) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51793211101706 ops=23347312 p=12 *)
Lemma bsim_17342_00 : halts (TM_from_str "1RB0RA_1LC1LF_1RA1LD_0LE0RA_1LB0LG_1LA1LC_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23347328). vm_cast_no_check (eq_refl (Some true)). Qed.
