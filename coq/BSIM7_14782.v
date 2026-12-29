(* BSIM7_14782.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95998004356452 ops=23708985 p=12 *)
Lemma bsim_14782_00 : halts (TM_from_str "1RB1RG_0LC1RA_1LF0RD_0RE1RD_1LB1RF_0RB0LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23709001). vm_cast_no_check (eq_refl (Some true)). Qed.
