(* BSIM7_4694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4916618222216 ops=29865552 p=8 *)
Lemma bsim_4694_00 : halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_0LA0RE_0LF1LF_0LC1RD_1LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29865568). vm_cast_no_check (eq_refl (Some true)). Qed.
