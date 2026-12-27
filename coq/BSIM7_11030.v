(* BSIM7_11030.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11030) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1203617849973 ops=22506969 p=12 *)
Lemma bsim_11030_00 : halts (TM_from_str "1RB1RG_1LC0LA_1LE1RD_---1RC_1LF0LE_1LA0LB_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22506985). vm_cast_no_check (eq_refl (Some true)). Qed.
