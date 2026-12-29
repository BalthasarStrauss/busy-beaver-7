(* BSIM7_4863.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101231930021422 ops=64659709 p=12 *)
Lemma bsim_4863_00 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB0RF_1LA0LE_1RG0RE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64659725). vm_cast_no_check (eq_refl (Some true)). Qed.
