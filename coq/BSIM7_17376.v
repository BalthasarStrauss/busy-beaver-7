(* BSIM7_17376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46136072419060 ops=24381280 p=12 *)
Lemma bsim_17376_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_0LE0RE_1RA0LC_0RD0RG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24381296). vm_cast_no_check (eq_refl (Some true)). Qed.
