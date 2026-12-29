(* BSIM7_15115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20648458107671 ops=21162280 p=12 *)
Lemma bsim_15115_00 : halts (TM_from_str "1RB0RA_1LC1RE_1RB0LD_1LE0LF_1RA0LG_---1LC_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21162296). vm_cast_no_check (eq_refl (Some true)). Qed.
