(* BSIM7_5383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12028972399055 ops=24182819 p=12 *)
Lemma bsim_5383_00 : halts (TM_from_str "1RB1LF_0RC0RA_1RD1RA_1LE0LA_0RF0LD_0RF0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24182835). vm_cast_no_check (eq_refl (Some true)). Qed.
