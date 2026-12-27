(* BSIM7_10692.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10692) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46975867643689 ops=43773555 p=12 *)
Lemma bsim_10692_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LC1LA_0RA0RC_1LF0LG_1LA0RF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43773571). vm_cast_no_check (eq_refl (Some true)). Qed.
