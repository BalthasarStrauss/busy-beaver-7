(* BSIM7_3948.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3948) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24502721531 ops=25772490 p=8 *)
Lemma bsim_3948_00 : halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE0LB_1LF0LC_0RC0RE_0RB1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25772506). vm_cast_no_check (eq_refl (Some true)). Qed.
