(* BSIM7_10952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44179486672244 ops=46265997 p=10 *)
Lemma bsim_10952_00 : halts (TM_from_str "1RB1RE_1LC0RC_0RF1RD_1RF0LE_1LD1LE_1RG0RA_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46266013). vm_cast_no_check (eq_refl (Some true)). Qed.
