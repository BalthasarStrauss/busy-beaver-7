(* BSIM7_7064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7064) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27731604836132 ops=36899543 p=9 *)
Lemma bsim_7064_00 : halts (TM_from_str "1RB1LC_1LA0RE_0RD---_1LE1LA_1LF0LE_1RG0LD_0RA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36899559). vm_cast_no_check (eq_refl (Some true)). Qed.
