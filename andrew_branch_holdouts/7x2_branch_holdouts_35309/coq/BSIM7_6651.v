(* BSIM7_6651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=778803443129 ops=174812597 p=6 *)
Lemma bsim_6651_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB1RG_1RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 174812613). vm_cast_no_check (eq_refl (Some true)). Qed.
