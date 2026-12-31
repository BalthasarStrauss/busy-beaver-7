(* BSIM7_16959.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37488031782319 ops=23447447 p=12 *)
Lemma bsim_16959_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RB_1LA0LG_1LF---_0LD0RA_1LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23447463). vm_cast_no_check (eq_refl (Some true)). Qed.
