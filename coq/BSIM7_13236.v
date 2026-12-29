(* BSIM7_13236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153697082791658 ops=36265968 p=12 *)
Lemma bsim_13236_00 : halts (TM_from_str "1RB0RA_1RC0RA_0LD1LF_1LA1LE_1LC0RF_1LE1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36265984). vm_cast_no_check (eq_refl (Some true)). Qed.
