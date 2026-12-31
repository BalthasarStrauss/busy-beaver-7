(* BSIM7_16599.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16599) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82720310316 ops=22379077 p=12 *)
Lemma bsim_16599_00 : halts (TM_from_str "1RB1LC_0RC0RD_0LD1RF_1LE1LC_1RA1LD_1RG0LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379093). vm_cast_no_check (eq_refl (Some true)). Qed.
