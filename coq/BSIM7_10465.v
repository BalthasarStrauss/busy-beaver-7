(* BSIM7_10465.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10465) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=255250301885 ops=44619145 p=12 *)
Lemma bsim_10465_00 : halts (TM_from_str "1RB0LG_1RC0RF_0LD1LA_1RA0RE_1LF---_1LC0RC_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44619161). vm_cast_no_check (eq_refl (Some true)). Qed.
