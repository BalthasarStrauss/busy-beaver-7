(* BSIM7_9932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18325751110710 ops=43393550 p=12 *)
Lemma bsim_9932_00 : halts (TM_from_str "1RB---_1LC1RC_1LD0LC_1RE0LB_1RF0RE_1RG0RD_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43393566). vm_cast_no_check (eq_refl (Some true)). Qed.
