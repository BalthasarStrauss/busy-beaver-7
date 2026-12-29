(* BSIM7_052.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 52) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116991817126 ops=260397276 p=12 *)
Lemma bsim_052_00 : halts (TM_from_str "1RB1LC_0LC1RF_0LE1LD_1LE0RG_1LA0LF_0RD1RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 260397292). vm_cast_no_check (eq_refl (Some true)). Qed.
