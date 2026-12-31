(* BSIM7_18060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6603745756815 ops=21451932 p=8 *)
Lemma bsim_18060_00 : halts (TM_from_str "1RB0LF_1LC0RE_1LD0LC_1LA0LB_1RB1LE_1LG---_0LD0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21451948). vm_cast_no_check (eq_refl (Some true)). Qed.
