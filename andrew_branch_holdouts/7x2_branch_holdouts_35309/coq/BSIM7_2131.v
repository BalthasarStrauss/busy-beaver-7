(* BSIM7_2131.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3004615127371 ops=8875140 p=10 *)
Lemma bsim_2131_00 : halts (TM_from_str "1RB0LA_0RC1RA_1LD1LC_0LE0RD_0RF1LC_1RG---_1RE1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 8875156). vm_cast_no_check (eq_refl (Some true)). Qed.
