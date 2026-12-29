(* BSIM7_14734.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195642499450 ops=25851887 p=4 *)
Lemma bsim_14734_00 : halts (TM_from_str "1RB0LE_1RC0RA_0LD0RD_0RB0RE_1LF1RG_1LA0LF_0LC---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25851903). vm_cast_no_check (eq_refl (Some true)). Qed.
