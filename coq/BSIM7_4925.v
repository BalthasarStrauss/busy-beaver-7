(* BSIM7_4925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=345715586623696 ops=27268124 p=10 *)
Lemma bsim_4925_00 : halts (TM_from_str "1RB1LD_0RC0RE_1RD0RF_1LA0LA_1RG0LC_0LC0RD_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27268140). vm_cast_no_check (eq_refl (Some true)). Qed.
