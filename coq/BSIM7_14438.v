(* BSIM7_14438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82752055164 ops=22379077 p=12 *)
Lemma bsim_14438_00 : halts (TM_from_str "1RB0RA_0RC0RD_0LD1RF_1LE1LC_1RD1LD_1RG0LA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379093). vm_cast_no_check (eq_refl (Some true)). Qed.
