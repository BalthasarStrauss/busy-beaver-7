(* BSIM7_12525.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87477131404780 ops=31749349 p=12 *)
Lemma bsim_12525_00 : halts (TM_from_str "1RB1LD_1LC1RE_1LF0LD_1LA1LE_0LC0RG_1RD---_1LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31749365). vm_cast_no_check (eq_refl (Some true)). Qed.
