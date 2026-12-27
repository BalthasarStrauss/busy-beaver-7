(* BSIM7_2583.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2583) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101338291178333 ops=27144025 p=12 *)
Lemma bsim_2583_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LE0LD_1RA0RB_0LA1RF_0RE1RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27144041). vm_cast_no_check (eq_refl (Some true)). Qed.
