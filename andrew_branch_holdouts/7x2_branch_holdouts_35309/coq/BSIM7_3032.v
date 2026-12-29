(* BSIM7_3032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36143039875 ops=26166416 p=12 *)
Lemma bsim_3032_00 : halts (TM_from_str "1RB0LF_0RC1RA_1LD0RE_1RE1RG_0RF1LE_0RG1LA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
