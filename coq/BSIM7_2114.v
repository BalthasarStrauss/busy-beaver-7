(* BSIM7_2114.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144501754783999 ops=29986246 p=12 *)
Lemma bsim_2114_00 : halts (TM_from_str "1RB---_1LC0RF_1LD1LC_0LE0LG_1RA0LD_1RC0RF_0LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29986262). vm_cast_no_check (eq_refl (Some true)). Qed.
