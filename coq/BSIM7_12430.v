(* BSIM7_12430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24660569775386 ops=21104856 p=12 *)
Lemma bsim_12430_00 : halts (TM_from_str "1RB0RD_1RC0RG_1LD0RA_1LE0LD_1RC0LF_0LE1LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21104872). vm_cast_no_check (eq_refl (Some true)). Qed.
