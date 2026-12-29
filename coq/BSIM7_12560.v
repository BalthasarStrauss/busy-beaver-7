(* BSIM7_12560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172840654932 ops=37643165 p=8 *)
Lemma bsim_12560_00 : halts (TM_from_str "1RB---_1RC0RA_1LD0RD_1LE0LE_1RF0LD_0RG0RE_1RB1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37643181). vm_cast_no_check (eq_refl (Some true)). Qed.
