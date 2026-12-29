(* BSIM7_7635.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7635) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=383257948357 ops=445233989 p=9 *)
Lemma bsim_7635_00 : halts (TM_from_str "1RB0LG_0RC1RF_0RD1RG_0LE0RB_1LF---_1LA1RA_1LD0LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 445234005). vm_cast_no_check (eq_refl (Some true)). Qed.
