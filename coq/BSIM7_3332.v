(* BSIM7_3332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135408704549195 ops=38070558 p=12 *)
Lemma bsim_3332_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RA1LD_1LE1LG_0LF0RC_1LC0LE_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38070574). vm_cast_no_check (eq_refl (Some true)). Qed.
