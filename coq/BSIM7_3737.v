(* BSIM7_3737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27441758842901 ops=29850333 p=12 *)
Lemma bsim_3737_00 : halts (TM_from_str "1RB1LE_0RC1RB_1RD1LC_1LE0RF_1LA1LD_1RG0LD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850349). vm_cast_no_check (eq_refl (Some true)). Qed.
