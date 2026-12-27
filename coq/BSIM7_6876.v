(* BSIM7_6876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13292499891524 ops=30473341 p=12 *)
Lemma bsim_6876_00 : halts (TM_from_str "1RB0RA_0RC0RF_1RD0RA_1LE1LG_1LA0LD_1RA1LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30473357). vm_cast_no_check (eq_refl (Some true)). Qed.
