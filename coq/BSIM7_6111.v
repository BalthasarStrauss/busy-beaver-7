(* BSIM7_6111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83881539122446 ops=23548466 p=9 *)
Lemma bsim_6111_00 : halts (TM_from_str "1RB0LD_0RC0RF_1LD0RE_0LE0LG_1LA0LC_1RB0RA_1LA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23548482). vm_cast_no_check (eq_refl (Some true)). Qed.
