(* BSIM7_12025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50699017119973 ops=31642380 p=10 *)
Lemma bsim_12025_00 : halts (TM_from_str "1RB1RA_0RC1RF_1LD0RG_1LE0LD_0RA1LD_---0RG_1LE1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31642396). vm_cast_no_check (eq_refl (Some true)). Qed.
