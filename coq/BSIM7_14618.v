(* BSIM7_14618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22293682248 ops=25446187 p=6 *)
Lemma bsim_14618_00 : halts (TM_from_str "1RB0LF_0LC1RD_1RA1LA_0RE0RG_1LB1RA_0RE0LC_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25446203). vm_cast_no_check (eq_refl (Some true)). Qed.
