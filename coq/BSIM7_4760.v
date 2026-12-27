(* BSIM7_4760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71245756920193 ops=21949831 p=10 *)
Lemma bsim_4760_00 : halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RA_0RF1RG_1RD1RF_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21949847). vm_cast_no_check (eq_refl (Some true)). Qed.
