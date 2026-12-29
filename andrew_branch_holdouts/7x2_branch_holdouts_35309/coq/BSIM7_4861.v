(* BSIM7_4861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101231930021422 ops=64659709 p=12 *)
Lemma bsim_4861_00 : halts (TM_from_str "1RB0RF_1LC0RC_1RA1LD_1RB1LE_1LD0LE_1RG0RE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64659725). vm_cast_no_check (eq_refl (Some true)). Qed.
