(* BSIM7_13826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49702058806 ops=22379077 p=12 *)
Lemma bsim_13826_00 : halts (TM_from_str "1RB1RB_0RC0RD_0LD1RF_1LE1LC_0RA1LD_0RG0LB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379093). vm_cast_no_check (eq_refl (Some true)). Qed.
