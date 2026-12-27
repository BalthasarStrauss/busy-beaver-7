(* BSIM7_1928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125305716084 ops=27879596 p=12 *)
Lemma bsim_1928_00 : halts (TM_from_str "1RB1LA_1RC0RG_0RD1RD_1LE0LB_1LF0LA_---0LC_1RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27879612). vm_cast_no_check (eq_refl (Some true)). Qed.
