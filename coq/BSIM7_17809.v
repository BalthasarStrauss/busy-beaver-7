(* BSIM7_17809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141137488610058 ops=22486921 p=12 *)
Lemma bsim_17809_00 : halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_1RF1RC_1LD0LA_---0RB_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22486937). vm_cast_no_check (eq_refl (Some true)). Qed.
