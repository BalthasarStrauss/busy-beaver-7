(* BSIM7_1445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75577206106030 ops=23533136 p=12 *)
Lemma bsim_1445_00 : halts (TM_from_str "1RB1RF_1RC0RE_1LD0RD_1RC0LE_1RA1LE_1RG1LD_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23533152). vm_cast_no_check (eq_refl (Some true)). Qed.
