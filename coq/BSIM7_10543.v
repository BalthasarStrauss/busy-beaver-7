(* BSIM7_10543.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10543) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26628408369 ops=21212258 p=12 *)
Lemma bsim_10543_00 : halts (TM_from_str "1RB1LC_0RC0RA_0LD1RG_1LE1LC_0RF1LD_---1RB_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212274). vm_cast_no_check (eq_refl (Some true)). Qed.
