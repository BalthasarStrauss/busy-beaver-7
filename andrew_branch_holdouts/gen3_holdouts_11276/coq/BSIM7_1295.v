(* BSIM7_1295.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1295) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=488457353904197 ops=130735685 p=12 *)
Lemma bsim_1295_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_1RG0RE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 130735701). vm_cast_no_check (eq_refl (Some true)). Qed.
