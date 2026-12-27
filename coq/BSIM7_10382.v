(* BSIM7_10382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13585933113222 ops=44285577 p=8 *)
Lemma bsim_10382_00 : halts (TM_from_str "1RB0RF_0RC1RG_1RD0RF_1LE0LD_1RF1LD_1RB1RA_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44285593). vm_cast_no_check (eq_refl (Some true)). Qed.
