(* BSIM7_7752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3277765830454 ops=29865552 p=8 *)
Lemma bsim_7752_00 : halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LA0LC_1LF---_0LC0RG_1RD1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29865568). vm_cast_no_check (eq_refl (Some true)). Qed.
