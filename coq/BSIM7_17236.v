(* BSIM7_17236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66216468154 ops=22379077 p=12 *)
Lemma bsim_17236_00 : halts (TM_from_str "1RB0RA_0RC0RD_0LD1RF_1LE1LC_1RF1LD_1RG0LA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379093). vm_cast_no_check (eq_refl (Some true)). Qed.
