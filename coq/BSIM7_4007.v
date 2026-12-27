(* BSIM7_4007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67389962694579 ops=34640316 p=12 *)
Lemma bsim_4007_00 : halts (TM_from_str "1RB1LD_0LB1RC_1RD0RE_1LA0LC_1RF0RA_---1RG_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34640332). vm_cast_no_check (eq_refl (Some true)). Qed.
