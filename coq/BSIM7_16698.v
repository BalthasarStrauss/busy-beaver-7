(* BSIM7_16698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35130628934151 ops=22812771 p=12 *)
Lemma bsim_16698_00 : halts (TM_from_str "1RB0LG_0RC0RA_1LD---_1LE1LG_1RF1LD_0LE0RB_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22812787). vm_cast_no_check (eq_refl (Some true)). Qed.
