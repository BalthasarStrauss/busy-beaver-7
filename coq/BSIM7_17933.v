(* BSIM7_17933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37290761221584 ops=24305255 p=12 *)
Lemma bsim_17933_00 : halts (TM_from_str "1RB0RA_1LC0LF_1LD0LB_0LE0LG_1RA1RG_0RG0RE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24305271). vm_cast_no_check (eq_refl (Some true)). Qed.
