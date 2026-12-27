(* BSIM7_4859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99378854952500 ops=32825945 p=12 *)
Lemma bsim_4859_00 : halts (TM_from_str "1RB1RD_1LC0RF_1RD1LD_1RE0LC_---1RB_1RG0RA_1LD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32825961). vm_cast_no_check (eq_refl (Some true)). Qed.
