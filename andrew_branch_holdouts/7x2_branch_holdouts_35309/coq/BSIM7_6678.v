(* BSIM7_6678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1660182988059809 ops=179776162 p=12 *)
Lemma bsim_6678_00 : halts (TM_from_str "1RB0RC_1LC0RG_---1LD_1LE1LB_0LF0LD_1LA0RD_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 179776178). vm_cast_no_check (eq_refl (Some true)). Qed.
