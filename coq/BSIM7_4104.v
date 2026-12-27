(* BSIM7_4104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50997065064810 ops=31942383 p=12 *)
Lemma bsim_4104_00 : halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0LD_1RC0RF_1RG0LC_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31942399). vm_cast_no_check (eq_refl (Some true)). Qed.
