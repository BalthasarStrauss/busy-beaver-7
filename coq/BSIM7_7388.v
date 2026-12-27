(* BSIM7_7388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28965352801867 ops=20814927 p=12 *)
Lemma bsim_7388_00 : halts (TM_from_str "1RB0RD_0RC0RG_1LD1RD_1LE0LD_1RF1LD_---1RG_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20814943). vm_cast_no_check (eq_refl (Some true)). Qed.
