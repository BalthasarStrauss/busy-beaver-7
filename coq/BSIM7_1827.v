(* BSIM7_1827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152538563164515 ops=26631651 p=12 *)
Lemma bsim_1827_00 : halts (TM_from_str "1RB1LF_1LC0LB_0LD1LD_1LE0LG_1RA0RE_1LB1RE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26631667). vm_cast_no_check (eq_refl (Some true)). Qed.
