(* BSIM7_6149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100295833901 ops=29184381 p=12 *)
Lemma bsim_6149_00 : halts (TM_from_str "1RB---_0RC0RD_1LD0LF_0LE0RA_1RA1LC_0LG0LD_0RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29184397). vm_cast_no_check (eq_refl (Some true)). Qed.
