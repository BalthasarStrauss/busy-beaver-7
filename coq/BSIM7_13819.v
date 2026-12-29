(* BSIM7_13819.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13819) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113216628617340 ops=22269410 p=10 *)
Lemma bsim_13819_00 : halts (TM_from_str "1RB0RF_1RC0LB_1LD0RE_---1LB_1RA1LB_0RD1RG_1LB1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22269426). vm_cast_no_check (eq_refl (Some true)). Qed.
