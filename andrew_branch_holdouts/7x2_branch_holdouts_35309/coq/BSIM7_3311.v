(* BSIM7_3311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22018658974644 ops=28998636 p=12 *)
Lemma bsim_3311_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RB1LE_0LD0LF_0LA0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28998652). vm_cast_no_check (eq_refl (Some true)). Qed.
