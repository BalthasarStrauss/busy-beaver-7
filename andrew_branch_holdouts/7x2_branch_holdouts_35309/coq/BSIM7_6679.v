(* BSIM7_6679.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1245137347981155 ops=179776162 p=12 *)
Lemma bsim_6679_00 : halts (TM_from_str "1RB1LE_1LC0RG_---1LD_1LE1LB_0LF0LD_1LA0RD_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 179776178). vm_cast_no_check (eq_refl (Some true)). Qed.
