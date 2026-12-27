(* BSIM7_1834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8526986445531 ops=26701847 p=9 *)
Lemma bsim_1834_00 : halts (TM_from_str "1RB0RA_1RC0RA_1LD0LE_0LF1LC_1LD0LA_1LA0LG_0LC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 26701863). vm_cast_no_check (eq_refl (Some true)). Qed.
