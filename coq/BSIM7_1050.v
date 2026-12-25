(* BSIM7_1050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1050) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=444019228457 ops=86407226 p=12 *)
Lemma bsim_1050_00 : halts (TM_from_str "1RB1LA_1LC0RD_1RB1LC_0RG0RE_1LF1LE_0LA1RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86407242). vm_cast_no_check (eq_refl (Some true)). Qed.
