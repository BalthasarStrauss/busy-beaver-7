(* BSIM7_8096.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8096) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86498734536722 ops=35319056 p=10 *)
Lemma bsim_8096_00 : halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LE1RB_1RA0LC_0RD0RG_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35319072). vm_cast_no_check (eq_refl (Some true)). Qed.
