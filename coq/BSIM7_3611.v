(* BSIM7_3611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3831360983409 ops=39596572 p=12 *)
Lemma bsim_3611_00 : halts (TM_from_str "1RB1LE_0RC---_0RD1RE_1RE0LG_1RF0RD_1LD0RA_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39596588). vm_cast_no_check (eq_refl (Some true)). Qed.
