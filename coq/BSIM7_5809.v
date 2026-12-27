(* BSIM7_5809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3905931839541 ops=30704922 p=6 *)
Lemma bsim_5809_00 : halts (TM_from_str "1RB---_1RC1RB_1RD0LD_0LE0RA_0RG1LF_1LG1LE_1LA0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30704938). vm_cast_no_check (eq_refl (Some true)). Qed.
