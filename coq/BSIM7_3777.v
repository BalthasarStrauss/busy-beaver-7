(* BSIM7_3777.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3777) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120912162863186 ops=20745036 p=8 *)
Lemma bsim_3777_00 : halts (TM_from_str "1RB1RF_1RC1RG_0LD0RF_1LF0RE_1LC0LG_1RA0LC_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20745052). vm_cast_no_check (eq_refl (Some true)). Qed.
