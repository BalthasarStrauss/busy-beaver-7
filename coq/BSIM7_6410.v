(* BSIM7_6410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27138421396698 ops=24114180 p=12 *)
Lemma bsim_6410_00 : halts (TM_from_str "1RB1LG_0RC0RD_0LD---_1RE1LA_0RF0LF_1RG0RA_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24114196). vm_cast_no_check (eq_refl (Some true)). Qed.
