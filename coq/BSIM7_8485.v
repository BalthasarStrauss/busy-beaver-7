(* BSIM7_8485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83912774952144 ops=40109681 p=12 *)
Lemma bsim_8485_00 : halts (TM_from_str "1RB0LC_1RC1RD_1LA0LC_0RE0RG_0RB1RF_0RB0RE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40109697). vm_cast_no_check (eq_refl (Some true)). Qed.
