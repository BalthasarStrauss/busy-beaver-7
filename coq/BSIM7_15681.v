(* BSIM7_15681.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15681) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301687060348 ops=27083432 p=12 *)
Lemma bsim_15681_00 : halts (TM_from_str "1RB0LE_0RC0LC_1RD0RF_1LE0RG_1RB0LD_1RA0RF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
