(* BSIM7_17303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23630571547320 ops=24316093 p=12 *)
Lemma bsim_17303_00 : halts (TM_from_str "1RB1RA_0RC0RF_1LD0RA_1LE1RE_0LF0LE_1RG0LD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24316109). vm_cast_no_check (eq_refl (Some true)). Qed.
