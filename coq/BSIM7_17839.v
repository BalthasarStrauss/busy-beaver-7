(* BSIM7_17839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45738191392119 ops=24917333 p=7 *)
Lemma bsim_17839_00 : halts (TM_from_str "1RB1LC_0RC0RG_1RD0LD_1LE1RF_1LF0LE_0RA1RA_1RA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24917349). vm_cast_no_check (eq_refl (Some true)). Qed.
